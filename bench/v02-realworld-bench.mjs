#!/usr/bin/env node
/**
 * Ibex TS v0.2 Real-World App Kernel Benchmark (10 Arms, Apple M5 Max arm64).
 *
 * Benchmarks all 5 multi-feature `.ibx.ts` kernels in `bench/v02-kernels/`:
 *   1. `fuzzy-bm25-search`      — 25,000-row IBSL v1 UTF-8 string slab search + monomorphized top-K sort (multi-file!)
 *   2. `binary-crdt-merge`      — Two 10,000-op (160 KiB each) binary LWW-Element-Set CRDT log merge (`read*LE`/`write*LE` + `switch`)
 *   3. `json-token-scan`        — 512 KiB UTF-8 NDJSON structural scanner into caller-owned `Uint32Array` spans
 *   4. `audio-biquad-fft`       — 4-stage stereo biquad EQ (16,384 `Float32Array`) + 2,048-pt radix-2 FFT (`f64Table`)
 *   5. `spatial-hash-broadphase`— 4,096-entity 2D physics spatial hash collision detection (`Float32Array` + `Int32Array` + `Uint16Array`, multi-file!)
 *
 * Compiles each kernel with `ibex3c --ibx --bundle` and verifies bit-identical answers across:
 *   ibex-ts-native (lib*.a), rust-opt (-O3 LTO), ibex3-aot, hermes (HBC 99), ibex3, ibex-ts-ibc (OTA),
 *   ibex-ts-bun vs bun, and ibex-ts-node vs node.
 *
 * @ref LLP 0020.001#23-invariant-defined-expressiveness-fence — v0.2 real-world benchmark suite
 */

import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync, rmSync, statSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { brotliCompressSync, constants as zlibConst } from 'node:zlib';

const ROOT = resolve(import.meta.dirname, '..');
const KERNELS_DIR = resolve(import.meta.dirname, 'v02-kernels');
const IBEX3C = resolve(ROOT, 'target/release/ibex3c');
const IBEX3 = resolve(ROOT, 'target/release/ibex3');
const IBEX_AOT_RT = resolve(ROOT, 'target/release/libibex_aot_rt.a');
const HERMES_DIR = '/Users/ccheever/.cache/exact/hermes/6badada76212-debug-vanilla-bacf02a7c3897c-oapple/bin';
const HERMES = join(HERMES_DIR, 'hermes');
const HERMESC = join(HERMES_DIR, 'hermesc');

function which(cmd) {
  const r = spawnSync('which', [cmd], { encoding: 'utf8' });
  return r.status === 0 ? r.stdout.trim() : null;
}

function median(xs) {
  const s = [...xs].sort((a, b) => a - b);
  return s[Math.floor(s.length / 2)];
}

function brotliSize(str) {
  return brotliCompressSync(Buffer.from(str, 'utf8'), {
    params: { [zlibConst.BROTLI_PARAM_QUALITY]: 11 },
  }).length;
}

function runCmd(cmd, args) {
  const t0 = process.hrtime.bigint();
  const r = spawnSync('/usr/bin/time', ['-l', cmd, ...args], {
    encoding: 'utf8',
    maxBuffer: 16 * 1024 * 1024,
  });
  const t1 = process.hrtime.bigint();
  let rssKib = 0;
  for (const line of (r.stderr || '').split('\n')) {
    const m = /^\s*(\d+)\s+maximum resident set size/.exec(line);
    if (m) rssKib = Math.round(Number(m[1]) / 1024);
  }
  return {
    code: r.status ?? 1,
    stdout: r.stdout || '',
    stderr: r.stderr || '',
    wall_ms: Number(t1 - t0) / 1e6,
    rss_kib: rssKib,
  };
}

function timedCompile(cmd, args) {
  const t0 = process.hrtime.bigint();
  const r = spawnSync(cmd, args, { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 });
  const t1 = process.hrtime.bigint();
  if (r.status !== 0) {
    throw new Error(`compile failed: ${cmd} ${args.join(' ')}\n${r.stderr}\n${r.stdout}`);
  }
  return Number(t1 - t0) / 1e6;
}

function parseBenchOut(stdout) {
  const m = /BENCH\s+ms=([0-9.eE+-]+)\s+ans=([^\s]+)/.exec(stdout);
  if (!m) throw new Error(`missing BENCH line:\n${stdout}`);
  return { ms: Number(m[1]), ans: m[2] };
}

function jsTimerHeader(reps = 10) {
  return `
const __now = (typeof performance !== "undefined" && performance.now)
  ? () => performance.now()
  : () => Date.now();
const __log = typeof print === "function" ? print : console.log;
function __bench(fn) {
  fn();
  const times = [];
  let ans = 0;
  for (let r = 0; r < 5; r++) {
    const t0 = __now();
    for (let k = 0; k < ${reps}; k++) ans = fn();
    const t1 = __now();
    times.push((t1 - t0) / ${reps});
  }
  times.sort((a, b) => a - b);
  __log("BENCH ms=" + times[2].toFixed(4) + " ans=" + ans);
}
`;
}

function buildWorkloads() {
  // 1. fuzzy-bm25-search: 25,000-row IBSL v1 UTF-8 string slab search + top-20 monomorphized sort
  const bm25JsSetup = `
function buildDocSlab(n) {
  const titles = [
    "Exact Fast Native TypeScript Engine",
    "Browser Zero Wasm Layout Helper",
    "Exact TypeScript Kernel Compiler",
    "Rust Virtualized List SumTree",
    "Audio Biquad DSP Filter Stage",
    "Binary CRDT Log Merge Protocol",
    "Exact Native TypeScript Slab Search",
    "Spatial Hash Broadphase Grid",
  ];
  const tags = ["core", "perf", "web", "dsp"];
  const titleBytes = titles.map((s) => {
    const a = new Uint8Array(s.length);
    for (let i = 0; i < s.length; i++) a[i] = s.charCodeAt(i);
    return a;
  });
  const tagBytes = tags.map((s) => {
    const a = new Uint8Array(s.length);
    for (let i = 0; i < s.length; i++) a[i] = s.charCodeAt(i);
    return a;
  });
  // Pool holds the 8 unique titles + 4 unique tags contiguously (deduplicated string pool!)
  const tOff = [], tLen = [], gOff = [], gLen = [];
  let poolLen = 0;
  for (let i = 0; i < titleBytes.length; i++) { tOff.push(poolLen); tLen.push(titleBytes[i].length); poolLen += titleBytes[i].length; }
  for (let i = 0; i < tagBytes.length; i++) { gOff.push(poolLen); gLen.push(tagBytes[i].length); poolLen += tagBytes[i].length; }
  const stride = 32; // title(8) + tag(8) + boost(8) + category(4) + pad(4)
  const dirOff = 64;
  const rowsOff = dirOff + n * 24;
  const poolOff = rowsOff + n * stride;
  const total = poolOff + poolLen;
  const ab = new ArrayBuffer(total);
  const u8 = new Uint8Array(ab);
  const dv = new DataView(ab);
  u8[0] = 73; u8[1] = 66; u8[2] = 83; u8[3] = 76;
  dv.setUint32(4, 1, true);
  dv.setUint32(24, n, true);
  dv.setUint32(28, stride, true);
  dv.setUint32(32, 1, true); // SLAB_FLAG_ASCII_ONLY
  dv.setUint32(36, dirOff, true);
  dv.setUint32(40, rowsOff, true);
  dv.setUint32(44, poolOff, true);
  dv.setUint32(48, poolLen, true);
  dv.setUint32(56, total, true);
  let p = poolOff;
  for (let i = 0; i < titleBytes.length; i++) { u8.set(titleBytes[i], p); p += titleBytes[i].length; }
  for (let i = 0; i < tagBytes.length; i++) { u8.set(tagBytes[i], p); p += tagBytes[i].length; }
  const u32 = new Uint32Array(ab, rowsOff, (n * stride) >>> 2);
  const f64 = new Float64Array(ab, rowsOff, (n * stride) >>> 3);
  for (let i = 0; i < n; i++) {
    const ti = i & 7;
    const gi = (i * 3) & 3;
    const r32 = i * 8;
    u32[r32] = tOff[ti];
    u32[r32 + 1] = tLen[ti];
    u32[r32 + 2] = gOff[gi];
    u32[r32 + 3] = gLen[gi];
    f64[i * 4 + 2] = 1.0 + ((i * 37) & 255) * 0.125;
    u32[r32 + 6] = i & 7;
  }
  return u8;
}
function encAscii(s) { const b = new Uint8Array(s.length); for (let i = 0; i < s.length; i++) b[i] = s.charCodeAt(i); return b; }
const DOC_RAW = buildDocSlab(25000);
const QUERY = encAscii("typescript");
const TAG_F = encAscii("perf");
const OUT_IDX = new Uint32Array(25000);
const OUT_SCORES = new Float64Array(25000);
`;
  const bm25HandJs = `
${bm25JsSetup}
function containsFold(pool, ho, hl, needle) {
  const nl = needle.length;
  if (nl === 0) return true;
  if (nl > hl) return false;
  const lim = hl - nl;
  let n0 = needle[0]; if (n0 >= 65 && n0 <= 90) n0 += 32;
  for (let i = 0; i <= lim; i++) {
    let c = pool[ho + i]; if (c >= 65 && c <= 90) c += 32;
    if (c === n0) {
      let j = 1;
      while (j < nl) {
        let a = pool[ho + i + j], b = needle[j];
        if (a >= 65 && a <= 90) a += 32;
        if (b >= 65 && b <= 90) b += 32;
        if (a !== b) break;
        j++;
      }
      if (j === nl) return true;
    }
  }
  return false;
}
function startsWith(pool, ho, hl, p) {
  if (hl < p.length) return false;
  for (let i = 0; i < p.length; i++) if (pool[ho + i] !== p[i]) return false;
  return true;
}
function eqBytes(pool, ho, hl, b) {
  if (hl !== b.length) return false;
  for (let i = 0; i < hl; i++) if (pool[ho + i] !== b[i]) return false;
  return true;
}
const PREFIX_E = encAscii("Exact");
const _dv = new DataView(DOC_RAW.buffer, DOC_RAW.byteOffset, DOC_RAW.byteLength);
const _rowsOff = _dv.getUint32(40, true);
const _poolOff = _dv.getUint32(44, true);
const _poolLen = _dv.getUint32(48, true);
const _u32 = new Uint32Array(DOC_RAW.buffer, _rowsOff, 25000 * 8);
const _f64 = new Float64Array(DOC_RAW.buffer, _rowsOff, 25000 * 4);
const _pool = new Uint8Array(DOC_RAW.buffer, _poolOff, _poolLen);
function handRun() {
  let found = 0;
  for (let i = 0; i < 25000; i++) {
    const r32 = i * 8;
    const cat = _u32[r32 + 6];
    if (((1 << (cat & 31)) & 0x55) === 0) continue;
    const to = _u32[r32], tl = _u32[r32 + 1];
    if (containsFold(_pool, to, tl, QUERY)) {
      let s = _f64[i * 4 + 2] * 1.5;
      if (startsWith(_pool, to, tl, PREFIX_E)) s += 4.0;
      if (eqBytes(_pool, _u32[r32 + 2], _u32[r32 + 3], TAG_F)) s += 2.5;
      OUT_IDX[found] = found;
      OUT_SCORES[found] = s;
      found++;
    }
  }
  const topK = 20;
  for (let i = 1; i < topK; i++) {
    const k = OUT_IDX[i]; let j = i - 1;
    while (j >= 0 && OUT_SCORES[OUT_IDX[j]] < OUT_SCORES[k]) { OUT_IDX[j + 1] = OUT_IDX[j]; j--; }
    OUT_IDX[j + 1] = k;
  }
  let minTop = OUT_SCORES[OUT_IDX[topK - 1]];
  for (let i = topK; i < found; i++) {
    const sc = OUT_SCORES[i];
    if (sc > minTop) {
      OUT_IDX[topK - 1] = i;
      let j = topK - 1;
      while (j > 0 && OUT_SCORES[OUT_IDX[j - 1]] < OUT_SCORES[OUT_IDX[j]]) {
        const t = OUT_IDX[j]; OUT_IDX[j] = OUT_IDX[j - 1]; OUT_IDX[j - 1] = t; j--;
      }
      minTop = OUT_SCORES[OUT_IDX[topK - 1]];
    }
  }
  return Math.floor(OUT_SCORES[OUT_IDX[0]] * 1000) + found;
}
__bench(handRun);
`;
  const bm25IbxCall = `
${bm25JsSetup}
const DOC_SLAB = __ibxOpenSlab(DOC_RAW, 32);
__bench(() => {
  const k = searchAndRank(DOC_SLAB, QUERY, TAG_F, 0x55, OUT_IDX, OUT_SCORES, 20);
  // Count matches via score sum + top score for exact verification
  let top = Math.floor(OUT_SCORES[OUT_IDX[0]] * 1000);
  // Also scan matches count from OUT_IDX/found? Compare top score + sum of top-20!
  let s = 0;
  for (let i = 0; i < k; i++) s += Math.floor(OUT_SCORES[OUT_IDX[i]] * 100);
  return top + s;
});
`;
  // Make handRun return the exact same checksum `top + sum(floor(top20*100))`!
  const bm25HandJsFixed = bm25HandJs.replace(
    'return Math.floor(OUT_SCORES[OUT_IDX[0]] * 1000) + found;',
    'let s = Math.floor(OUT_SCORES[OUT_IDX[0]] * 1000); for (let i = 0; i < topK; i++) s += Math.floor(OUT_SCORES[OUT_IDX[i]] * 100); return s;'
  );
  const bm25CMain = `
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include "fuzzy_bm25_search.h"
static double now_ms(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec * 1000.0 + ts.tv_nsec * 1e-6; }
int main(void) {
    const char *titles[8] = {
        "Exact Fast Native TypeScript Engine",
        "Browser Zero Wasm Layout Helper",
        "Exact TypeScript Kernel Compiler",
        "Rust Virtualized List SumTree",
        "Audio Biquad DSP Filter Stage",
        "Binary CRDT Log Merge Protocol",
        "Exact Native TypeScript Slab Search",
        "Spatial Hash Broadphase Grid",
    };
    const char *tags[4] = { "core", "perf", "web", "dsp" };
    uint32_t tOff[8], tLen[8], gOff[4], gLen[4], poolLen = 0;
    for (int i = 0; i < 8; i++) { tOff[i] = poolLen; tLen[i] = (uint32_t)strlen(titles[i]); poolLen += tLen[i]; }
    for (int i = 0; i < 4; i++) { gOff[i] = poolLen; gLen[i] = (uint32_t)strlen(tags[i]); poolLen += gLen[i]; }
    uint32_t n = 25000, stride = 32, dirOff = 64, rowsOff = dirOff + n * 24, poolOff = rowsOff + n * stride;
    size_t total = (size_t)poolOff + (size_t)poolLen;
    uint8_t *buf = (uint8_t *)calloc(total, 1);
    memcpy(buf, "IBSL", 4);
    uint32_t ver = 1, flags = 1; uint64_t tot64 = total;
    memcpy(buf + 4, &ver, 4); memcpy(buf + 24, &n, 4); memcpy(buf + 28, &stride, 4); memcpy(buf + 32, &flags, 4);
    memcpy(buf + 36, &dirOff, 4); memcpy(buf + 40, &rowsOff, 4); memcpy(buf + 44, &poolOff, 4); memcpy(buf + 48, &poolLen, 4);
    memcpy(buf + 56, &tot64, 8);
    uint32_t p = poolOff;
    for (int i = 0; i < 8; i++) { memcpy(buf + p, titles[i], tLen[i]); p += tLen[i]; }
    for (int i = 0; i < 4; i++) { memcpy(buf + p, tags[i], gLen[i]); p += gLen[i]; }
    for (uint32_t i = 0; i < n; i++) {
        uint8_t *row = buf + rowsOff + (size_t)i * stride;
        uint32_t ti = i & 7, gi = (i * 3) & 3, cat = i & 7;
        double boost = 1.0 + (double)((i * 37) & 255) * 0.125;
        memcpy(row + 0, &tOff[ti], 4); memcpy(row + 4, &tLen[ti], 4);
        memcpy(row + 8, &gOff[gi], 4); memcpy(row + 12, &gLen[gi], 4);
        memcpy(row + 16, &boost, 8); memcpy(row + 24, &cat, 4);
    }
    uint32_t *outIdx = (uint32_t *)calloc(n, sizeof(uint32_t));
    double *outScores = (double *)calloc(n, sizeof(double));
    int32_t k = 0; const char *msg = NULL;
    if (fuzzy_bm25_search_searchAndRank(buf, (uint32_t)total, (const uint8_t *)"typescript", 10u, (const uint8_t *)"perf", 4u, 0x55u, outIdx, n, outScores, n, 20, &k, &msg) != 0u) return 1;
    double times[5]; int64_t ans = 0;
    for (int r = 0; r < 5; r++) {
        double t0 = now_ms();
        if (fuzzy_bm25_search_searchAndRank(buf, (uint32_t)total, (const uint8_t *)"typescript", 10u, (const uint8_t *)"perf", 4u, 0x55u, outIdx, n, outScores, n, 20, &k, &msg) != 0u) return 1;
        int64_t s = (int64_t)floor(outScores[outIdx[0]] * 1000.0);
        for (int i = 0; i < k; i++) s += (int64_t)floor(outScores[outIdx[i]] * 100.0);
        double t1 = now_ms();
        times[r] = t1 - t0; ans = s;
    }
    for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) if (times[j] < times[i]) { double t = times[i]; times[i] = times[j]; times[j] = t; }
    printf("BENCH ms=%.4f ans=%lld\\n", times[2], (long long)ans);
    return 0;
}
`;
  const bm25Rust = `
use std::time::Instant;
#[inline]
fn contains_fold(h: &[u8], n: &[u8]) -> bool {
    if n.is_empty() { return true; }
    if n.len() > h.len() { return false; }
    let n0 = n[0].to_ascii_lowercase();
    for i in 0..=(h.len() - n.len()) {
        if h[i].to_ascii_lowercase() == n0
            && h[i + 1..i + n.len()].iter().zip(&n[1..]).all(|(a, b)| a.to_ascii_lowercase() == b.to_ascii_lowercase())
        {
            return true;
        }
    }
    false
}
fn main() {
    let titles: [&[u8]; 8] = [
        b"Exact Fast Native TypeScript Engine", b"Browser Zero Wasm Layout Helper",
        b"Exact TypeScript Kernel Compiler", b"Rust Virtualized List SumTree",
        b"Audio Biquad DSP Filter Stage", b"Binary CRDT Log Merge Protocol",
        b"Exact Native TypeScript Slab Search", b"Spatial Hash Broadphase Grid",
    ];
    let tags: [&[u8]; 4] = [b"core", b"perf", b"web", b"dsp"];
    let mut pool = Vec::new();
    let mut t_off = [0usize; 8]; let mut t_len = [0usize; 8];
    let mut g_off = [0usize; 4]; let mut g_len = [0usize; 4];
    for i in 0..8 { t_off[i] = pool.len(); t_len[i] = titles[i].len(); pool.extend_from_slice(titles[i]); }
    for i in 0..4 { g_off[i] = pool.len(); g_len[i] = tags[i].len(); pool.extend_from_slice(tags[i]); }
    let n = 25000usize;
    let mut rows = vec![0u8; n * 32];
    for i in 0..n {
        let r = &mut rows[i * 32..(i + 1) * 32];
        let ti = i & 7; let gi = (i * 3) & 3;
        r[0..4].copy_from_slice(&(t_off[ti] as u32).to_le_bytes());
        r[4..8].copy_from_slice(&(t_len[ti] as u32).to_le_bytes());
        r[8..12].copy_from_slice(&(g_off[gi] as u32).to_le_bytes());
        r[12..16].copy_from_slice(&(g_len[gi] as u32).to_le_bytes());
        let boost = 1.0 + ((i * 37) & 255) as f64 * 0.125;
        r[16..24].copy_from_slice(&boost.to_le_bytes());
        r[24..28].copy_from_slice(&((i & 7) as u32).to_le_bytes());
    }
    let mut out_idx = vec![0u32; n];
    let mut out_scores = vec![0.0f64; n];
    let run = |out_idx: &mut [u32], out_scores: &mut [f64]| -> i64 {
        let mut found = 0usize;
        for i in 0..n {
            let r = &rows[i * 32..(i + 1) * 32];
            let cat = u32::from_le_bytes(r[24..28].try_into().unwrap());
            if ((1u32 << (cat & 31)) & 0x55) == 0 { continue; }
            let to = u32::from_le_bytes(r[0..4].try_into().unwrap()) as usize;
            let tl = u32::from_le_bytes(r[4..8].try_into().unwrap()) as usize;
            let title = &pool[to..to + tl];
            if contains_fold(title, b"typescript") {
                let mut s = f64::from_le_bytes(r[16..24].try_into().unwrap()) * 1.5;
                if title.starts_with(b"Exact") { s += 4.0; }
                let go = u32::from_le_bytes(r[8..12].try_into().unwrap()) as usize;
                let gl = u32::from_le_bytes(r[12..16].try_into().unwrap()) as usize;
                if &pool[go..go + gl] == b"perf" { s += 2.5; }
                out_idx[found] = found as u32;
                out_scores[found] = s;
                found += 1;
            }
        }
        let top_k = 20usize;
        for i in 1..top_k {
            let k = out_idx[i]; let mut j = i as isize - 1;
            while j >= 0 && out_scores[out_idx[j as usize] as usize] < out_scores[k as usize] {
                out_idx[(j + 1) as usize] = out_idx[j as usize]; j -= 1;
            }
            out_idx[(j + 1) as usize] = k;
        }
        let mut min_top = out_scores[out_idx[top_k - 1] as usize];
        for i in top_k..found {
            let sc = out_scores[i];
            if sc > min_top {
                out_idx[top_k - 1] = i as u32;
                let mut j = top_k - 1;
                while j > 0 && out_scores[out_idx[j - 1] as usize] < out_scores[out_idx[j] as usize] {
                    out_idx.swap(j, j - 1); j -= 1;
                }
                min_top = out_scores[out_idx[top_k - 1] as usize];
            }
        }
        let mut ans = (out_scores[out_idx[0] as usize] * 1000.0).floor() as i64;
        for i in 0..top_k { ans += (out_scores[out_idx[i] as usize] * 100.0).floor() as i64; }
        ans
    };
    std::hint::black_box(run(&mut out_idx, &mut out_scores));
    let mut times = [0.0f64; 5]; let mut ans = 0i64;
    for r in 0..5 {
        let t0 = Instant::now();
        ans = std::hint::black_box(run(&mut out_idx, &mut out_scores));
        times[r] = t0.elapsed().as_secs_f64() * 1000.0;
    }
    times.sort_by(f64::total_cmp);
    println!("BENCH ms={:.4} ans={}", times[2], ans);
}
`;

  // 2. binary-crdt-merge: two 10,000-op binary LWW CRDT logs (160 KiB each)
  const crdtJsSetup = `
function buildCrdtLog(n, seed) {
  const buf = new Uint8Array(n * 16);
  const dv = new DataView(buf.buffer);
  let key = seed;
  for (let i = 0; i < n; i++) {
    key += 1 + ((i * 7 + seed) & 3);
    const o = i * 16;
    dv.setUint32(o, key >>> 0, true);
    dv.setUint32(o + 4, (100 + ((i * 13 + seed * 5) & 1023)) >>> 0, true);
    dv.setUint16(o + 8, (1 + ((i + seed) & 15)) >>> 0, true);
    buf[o + 10] = 1 + ((i + seed) % 3);
    buf[o + 11] = 0;
    dv.setFloat32(o + 12, ((i & 255) - 100) * 0.25, true);
  }
  return buf;
}
const LOG_A = buildCrdtLog(10000, 1);
const LOG_B = buildCrdtLog(10000, 2);
const OUT_LOG = new Uint8Array(20000 * 16);
function crdtChecksum(cnt) {
  const dv = new DataView(OUT_LOG.buffer);
  let s = cnt;
  for (let i = 0; i < cnt; i += 97) s = (s + (dv.getUint32(i * 16, true) & 255) + Math.floor(dv.getFloat32(i * 16 + 12, true))) | 0;
  return s;
}
`;
  const crdtHandJs = `
${crdtJsSetup}
const _dvA = new DataView(LOG_A.buffer), _dvB = new DataView(LOG_B.buffer), _dvO = new DataView(OUT_LOG.buffer);
function copyRec(src, dvS, so, po) {
  _dvO.setUint32(po, dvS.getUint32(so, true), true);
  _dvO.setUint32(po + 4, dvS.getUint32(so + 4, true), true);
  _dvO.setUint16(po + 8, dvS.getUint16(so + 8, true), true);
  OUT_LOG[po + 10] = src[so + 10]; OUT_LOG[po + 11] = src[so + 11];
  _dvO.setFloat32(po + 12, dvS.getFloat32(so + 12, true), true);
}
function handMerge() {
  let pa = 0, pb = 0, po = 0;
  const lenA = LOG_A.length, lenB = LOG_B.length, cap = OUT_LOG.length;
  while (pa + 16 <= lenA && pb + 16 <= lenB && po + 16 <= cap) {
    const ka = _dvA.getUint32(pa, true), kb = _dvB.getUint32(pb, true);
    if (ka < kb) { copyRec(LOG_A, _dvA, pa, po); pa += 16; po += 16; }
    else if (kb < ka) { copyRec(LOG_B, _dvB, pb, po); pb += 16; po += 16; }
    else {
      const la = _dvA.getUint32(pa + 4, true), lb = _dvB.getUint32(pb + 4, true);
      const na = _dvA.getUint16(pa + 8, true), nb = _dvB.getUint16(pb + 8, true);
      const opa = LOG_A[pa + 10], opb = LOG_B[pb + 10];
      if (opa === 3 && opb === 3) {
        const maxL = la >= lb ? la : lb;
        const maxN = la > lb ? na : (lb > la ? nb : (na >= nb ? na : nb));
        _dvO.setUint32(po, ka, true); _dvO.setUint32(po + 4, maxL, true); _dvO.setUint16(po + 8, maxN, true);
        OUT_LOG[po + 10] = 3; OUT_LOG[po + 11] = 0;
        _dvO.setFloat32(po + 12, _dvA.getFloat32(pa + 12, true) + _dvB.getFloat32(pb + 12, true), true);
      } else {
        const aWins = la > lb || (la === lb && na >= nb);
        const winOp = aWins ? opa : opb;
        if (winOp === 2) {
          _dvO.setUint32(po, ka, true); _dvO.setUint32(po + 4, aWins ? la : lb, true); _dvO.setUint16(po + 8, aWins ? na : nb, true);
          OUT_LOG[po + 10] = 2; OUT_LOG[po + 11] = 1; _dvO.setFloat32(po + 12, 0.0, true);
        } else if (aWins) copyRec(LOG_A, _dvA, pa, po);
        else copyRec(LOG_B, _dvB, pb, po);
      }
      pa += 16; pb += 16; po += 16;
    }
  }
  while (pa + 16 <= lenA && po + 16 <= cap) { copyRec(LOG_A, _dvA, pa, po); pa += 16; po += 16; }
  while (pb + 16 <= lenB && po + 16 <= cap) { copyRec(LOG_B, _dvB, pb, po); pb += 16; po += 16; }
  return crdtChecksum(po >>> 4);
}
__bench(handMerge);
`;
  const crdtIbxCall = `
${crdtJsSetup}
__bench(() => crdtChecksum(mergeCrdtLogs(LOG_A, LOG_B, OUT_LOG)));
`;
  const crdtCMain = `
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include "binary_crdt_merge.h"
static double now_ms(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec * 1000.0 + ts.tv_nsec * 1e-6; }
static uint8_t *build_log(uint32_t n, uint32_t seed) {
    uint8_t *b = (uint8_t *)calloc((size_t)n * 16, 1);
    uint32_t key = seed;
    for (uint32_t i = 0; i < n; i++) {
        key += 1 + ((i * 7 + seed) & 3);
        uint32_t o = i * 16, lam = 100 + ((i * 13 + seed * 5) & 1023);
        uint16_t nid = (uint16_t)(1 + ((i + seed) & 15));
        float val = (float)(((int32_t)(i & 255) - 100) * 0.25);
        memcpy(b + o, &key, 4); memcpy(b + o + 4, &lam, 4); memcpy(b + o + 8, &nid, 2);
        b[o + 10] = (uint8_t)(1 + ((i + seed) % 3)); b[o + 11] = 0;
        memcpy(b + o + 12, &val, 4);
    }
    return b;
}
int main(void) {
    uint8_t *la = build_log(10000, 1), *lb = build_log(10000, 2);
    uint8_t *out = (uint8_t *)calloc(20000 * 16, 1);
    int32_t cnt = 0; const char *msg = NULL;
    if (binary_crdt_merge_mergeCrdtLogs(la, 160000u, lb, 160000u, out, 320000u, &cnt, &msg) != 0u) return 1;
    double times[5]; int32_t ans = 0;
    for (int r = 0; r < 5; r++) {
        double t0 = now_ms();
        if (binary_crdt_merge_mergeCrdtLogs(la, 160000u, lb, 160000u, out, 320000u, &cnt, &msg) != 0u) return 1;
        double t1 = now_ms();
        times[r] = t1 - t0;
        int32_t s = cnt;
        for (int32_t i = 0; i < cnt; i += 97) {
            uint32_t k; float v; memcpy(&k, out + i * 16, 4); memcpy(&v, out + i * 16 + 12, 4);
            s += (int32_t)(k & 255u) + (int32_t)floor((double)v);
        }
        ans = s;
    }
    for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) if (times[j] < times[i]) { double t = times[i]; times[i] = times[j]; times[j] = t; }
    printf("BENCH ms=%.4f ans=%d\\n", times[2], ans);
    return 0;
}
`;
  const crdtRust = `
use std::time::Instant;
fn build_log(n: usize, seed: u32) -> Vec<u8> {
    let mut b = vec![0u8; n * 16];
    let mut key = seed;
    for i in 0..n {
        key += 1 + (((i as u32) * 7 + seed) & 3);
        let o = i * 16;
        let lam = 100 + (((i as u32) * 13 + seed * 5) & 1023);
        let nid = (1 + ((i as u32 + seed) & 15)) as u16;
        let val = (((i & 255) as i32 - 100) as f64 * 0.25) as f32;
        b[o..o + 4].copy_from_slice(&key.to_le_bytes());
        b[o + 4..o + 8].copy_from_slice(&lam.to_le_bytes());
        b[o + 8..o + 10].copy_from_slice(&nid.to_le_bytes());
        b[o + 10] = (1 + ((i as u32 + seed) % 3)) as u8;
        b[o + 12..o + 16].copy_from_slice(&val.to_le_bytes());
    }
    b
}
fn merge(a: &[u8], b: &[u8], out: &mut [u8]) -> i32 {
    let (mut pa, mut pb, mut po) = (0usize, 0usize, 0usize);
    while pa + 16 <= a.len() && pb + 16 <= b.len() && po + 16 <= out.len() {
        let ka = u32::from_le_bytes(a[pa..pa + 4].try_into().unwrap());
        let kb = u32::from_le_bytes(b[pb..pb + 4].try_into().unwrap());
        if ka < kb { out[po..po + 16].copy_from_slice(&a[pa..pa + 16]); pa += 16; po += 16; }
        else if kb < ka { out[po..po + 16].copy_from_slice(&b[pb..pb + 16]); pb += 16; po += 16; }
        else {
            let la = u32::from_le_bytes(a[pa + 4..pa + 8].try_into().unwrap());
            let lb = u32::from_le_bytes(b[pb + 4..pb + 8].try_into().unwrap());
            let na = u16::from_le_bytes(a[pa + 8..pa + 10].try_into().unwrap());
            let nb = u16::from_le_bytes(b[pb + 8..pb + 10].try_into().unwrap());
            let (opa, opb) = (a[pa + 10], b[pb + 10]);
            if opa == 3 && opb == 3 {
                let max_l = la.max(lb);
                let max_n = if la > lb { na } else if lb > la { nb } else { na.max(nb) };
                let sum = f32::from_le_bytes(a[pa + 12..pa + 16].try_into().unwrap()) as f64
                    + f32::from_le_bytes(b[pb + 12..pb + 16].try_into().unwrap()) as f64;
                out[po..po + 4].copy_from_slice(&ka.to_le_bytes());
                out[po + 4..po + 8].copy_from_slice(&max_l.to_le_bytes());
                out[po + 8..po + 10].copy_from_slice(&max_n.to_le_bytes());
                out[po + 10] = 3; out[po + 11] = 0;
                out[po + 12..po + 16].copy_from_slice(&(sum as f32).to_le_bytes());
            } else {
                let a_wins = la > lb || (la == lb && na >= nb);
                let win_op = if a_wins { opa } else { opb };
                if win_op == 2 {
                    out[po..po + 4].copy_from_slice(&ka.to_le_bytes());
                    out[po + 4..po + 8].copy_from_slice(&(if a_wins { la } else { lb }).to_le_bytes());
                    out[po + 8..po + 10].copy_from_slice(&(if a_wins { na } else { nb }).to_le_bytes());
                    out[po + 10] = 2; out[po + 11] = 1;
                    out[po + 12..po + 16].copy_from_slice(&0.0f32.to_le_bytes());
                } else if a_wins { out[po..po + 16].copy_from_slice(&a[pa..pa + 16]); }
                else { out[po..po + 16].copy_from_slice(&b[pb..pb + 16]); }
            }
            pa += 16; pb += 16; po += 16;
        }
    }
    while pa + 16 <= a.len() && po + 16 <= out.len() { out[po..po + 16].copy_from_slice(&a[pa..pa + 16]); pa += 16; po += 16; }
    while pb + 16 <= b.len() && po + 16 <= out.len() { out[po..po + 16].copy_from_slice(&b[pb..pb + 16]); pb += 16; po += 16; }
    (po / 16) as i32
}
fn main() {
    let la = build_log(10000, 1); let lb = build_log(10000, 2);
    let mut out = vec![0u8; 320000];
    std::hint::black_box(merge(&la, &lb, &mut out));
    let mut times = [0.0f64; 5]; let mut ans = 0i32;
    for r in 0..5 {
        let t0 = Instant::now();
        let cnt = std::hint::black_box(merge(&la, &lb, &mut out));
        times[r] = t0.elapsed().as_secs_f64() * 1000.0;
        let mut s = cnt;
        let mut i = 0usize;
        while i < cnt as usize {
            let k = u32::from_le_bytes(out[i * 16..i * 16 + 4].try_into().unwrap());
            let v = f32::from_le_bytes(out[i * 16 + 12..i * 16 + 16].try_into().unwrap());
            s = s.wrapping_add((k & 255) as i32 + (v as f64).floor() as i32);
            i += 97;
        }
        ans = s;
    }
    times.sort_by(f64::total_cmp);
    println!("BENCH ms={:.4} ans={}", times[2], ans);
}
`;

  // 3. json-token-scan: 512 KiB NDJSON structural scanner
  const jsonJsSetup = `
function buildNdjson(targetBytes) {
  const row = '{"id":12345,"name":"exact\\\\"fast\\\\"","score":98.75,"ok":true,"tags":["ts","rust","web"]}\\n';
  const rlen = row.length;
  const reps = Math.floor(targetBytes / rlen);
  const buf = new Uint8Array(reps * rlen);
  for (let r = 0; r < reps; r++) {
    const off = r * rlen;
    for (let j = 0; j < rlen; j++) buf[off + j] = row.charCodeAt(j);
  }
  return buf;
}
const JSON_SRC = buildNdjson(524288);
const OUT_KIND = new Uint8Array(200000);
const OUT_START = new Uint32Array(200000);
const OUT_LEN = new Uint32Array(200000);
`;
  const jsonHandJs = `
${jsonJsSetup}
function handScan() {
  const n = JSON_SRC.length, cap = OUT_KIND.length;
  let i = 0, count = 0;
  while (i < n && count < cap) {
    const c = JSON_SRC[i];
    switch (c) {
      case 32: case 9: case 10: case 13: i++; break;
      case 123: OUT_KIND[count] = 1; OUT_START[count] = i; OUT_LEN[count] = 1; count++; i++; break;
      case 125: OUT_KIND[count] = 2; OUT_START[count] = i; OUT_LEN[count] = 1; count++; i++; break;
      case 91: OUT_KIND[count] = 3; OUT_START[count] = i; OUT_LEN[count] = 1; count++; i++; break;
      case 93: OUT_KIND[count] = 4; OUT_START[count] = i; OUT_LEN[count] = 1; count++; i++; break;
      case 58: OUT_KIND[count] = 5; OUT_START[count] = i; OUT_LEN[count] = 1; count++; i++; break;
      case 44: OUT_KIND[count] = 6; OUT_START[count] = i; OUT_LEN[count] = 1; count++; i++; break;
      case 34: {
        const st = i; i++;
        while (i < n) { const b = JSON_SRC[i]; if (b === 92) i += 2; else if (b === 34) { i++; break; } else i++; }
        const ep = i <= n ? i : n;
        OUT_KIND[count] = 7; OUT_START[count] = st; OUT_LEN[count] = ep - st; count++; break;
      }
      default: {
        const st = i; const isNum = (c >= 48 && c <= 57) || c === 45; i++;
        while (i < n) {
          const b = JSON_SRC[i];
          if (b === 32 || b === 9 || b === 10 || b === 13 || b === 44 || b === 125 || b === 93 || b === 58) break;
          i++;
        }
        OUT_KIND[count] = isNum ? 8 : 9; OUT_START[count] = st; OUT_LEN[count] = i - st; count++; break;
      }
    }
  }
  return count + OUT_LEN[count - 2];
}
__bench(handScan);
`;
  const jsonIbxCall = `
${jsonJsSetup}
__bench(() => { const c = scanJsonTokens(JSON_SRC, OUT_KIND, OUT_START, OUT_LEN); return c + OUT_LEN[c - 2]; });
`;
  const jsonCMain = `
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include "json_token_scan.h"
static double now_ms(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec * 1000.0 + ts.tv_nsec * 1e-6; }
int main(void) {
    const char *row = "{\\"id\\":12345,\\"name\\":\\"exact\\\\\\"fast\\\\\\"\\",\\"score\\":98.75,\\"ok\\":true,\\"tags\\":[\\"ts\\",\\"rust\\",\\"web\\"]}\\n";
    uint32_t rlen = (uint32_t)strlen(row), reps = 524288u / rlen, total = reps * rlen;
    uint8_t *src = (uint8_t *)malloc(total);
    for (uint32_t r = 0; r < reps; r++) memcpy(src + r * rlen, row, rlen);
    uint8_t *ok = (uint8_t *)calloc(200000, 1);
    uint32_t *os = (uint32_t *)calloc(200000, 4), *ol = (uint32_t *)calloc(200000, 4);
    int32_t c = 0; const char *msg = NULL;
    if (json_token_scan_scanJsonTokens(src, total, ok, 200000u, os, 200000u, ol, 200000u, &c, &msg) != 0u) return 1;
    double times[5]; int32_t ans = 0;
    for (int r = 0; r < 5; r++) {
        double t0 = now_ms();
        if (json_token_scan_scanJsonTokens(src, total, ok, 200000u, os, 200000u, ol, 200000u, &c, &msg) != 0u) return 1;
        double t1 = now_ms();
        times[r] = t1 - t0; ans = c + (int32_t)ol[c - 2];
    }
    for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) if (times[j] < times[i]) { double t = times[i]; times[i] = times[j]; times[j] = t; }
    printf("BENCH ms=%.4f ans=%d\\n", times[2], ans);
    return 0;
}
`;
  const jsonRust = `
use std::time::Instant;
fn scan(src: &[u8], out_k: &mut [u8], out_s: &mut [u32], out_l: &mut [u32]) -> usize {
    let (n, cap) = (src.len(), out_k.len());
    let (mut i, mut c) = (0usize, 0usize);
    while i < n && c < cap {
        let ch = src[i];
        match ch {
            b' ' | b'\\t' | b'\\n' | b'\\r' => i += 1,
            b'{' => { out_k[c] = 1; out_s[c] = i as u32; out_l[c] = 1; c += 1; i += 1; }
            b'}' => { out_k[c] = 2; out_s[c] = i as u32; out_l[c] = 1; c += 1; i += 1; }
            b'[' => { out_k[c] = 3; out_s[c] = i as u32; out_l[c] = 1; c += 1; i += 1; }
            b']' => { out_k[c] = 4; out_s[c] = i as u32; out_l[c] = 1; c += 1; i += 1; }
            b':' => { out_k[c] = 5; out_s[c] = i as u32; out_l[c] = 1; c += 1; i += 1; }
            b',' => { out_k[c] = 6; out_s[c] = i as u32; out_l[c] = 1; c += 1; i += 1; }
            b'"' => {
                let st = i; i += 1;
                while i < n { let b = src[i]; if b == b'\\\\' { i += 2; } else if b == b'"' { i += 1; break; } else { i += 1; } }
                let ep = i.min(n);
                out_k[c] = 7; out_s[c] = st as u32; out_l[c] = (ep - st) as u32; c += 1;
            }
            _ => {
                let st = i; let is_num = ch.is_ascii_digit() || ch == b'-'; i += 1;
                while i < n && !matches!(src[i], b' ' | b'\\t' | b'\\n' | b'\\r' | b',' | b'}' | b']' | b':') { i += 1; }
                out_k[c] = if is_num { 8 } else { 9 }; out_s[c] = st as u32; out_l[c] = (i - st) as u32; c += 1;
            }
        }
    }
    c
}
fn main() {
    let row = b"{\\"id\\":12345,\\"name\\":\\"exact\\\\\\"fast\\\\\\"\\",\\"score\\":98.75,\\"ok\\":true,\\"tags\\":[\\"ts\\",\\"rust\\",\\"web\\"]}\\n";
    let reps = 524288 / row.len();
    let mut src = Vec::with_capacity(reps * row.len());
    for _ in 0..reps { src.extend_from_slice(row); }
    let mut ok = vec![0u8; 200000]; let mut os = vec![0u32; 200000]; let mut ol = vec![0u32; 200000];
    std::hint::black_box(scan(&src, &mut ok, &mut os, &mut ol));
    let mut times = [0.0f64; 5]; let mut ans = 0usize;
    for r in 0..5 {
        let t0 = Instant::now();
        let c = std::hint::black_box(scan(&src, &mut ok, &mut os, &mut ol));
        times[r] = t0.elapsed().as_secs_f64() * 1000.0;
        ans = c + ol[c - 2] as usize;
    }
    times.sort_by(f64::total_cmp);
    println!("BENCH ms={:.4} ans={}", times[2], ans);
}
`;

  // 4. audio-biquad-fft: 16,384 Float32Array 4-stage biquad EQ + 2,048-pt radix-2 FFT
  const dspJsSetup = `
const N_AUD = 16384;
const N_FFT = 2048;
const SAMPLES = new Float32Array(N_AUD);
for (let i = 0; i < N_AUD; i++) SAMPLES[i] = Math.sin(i * 0.05) * 0.6 + Math.cos(i * 0.17) * 0.3;
const OUT_AUD = new Float32Array(N_AUD);
const RE = new Float64Array(N_FFT);
const IM = new Float64Array(N_FFT);
const TW_COS = new Float64Array(N_FFT >> 1);
const TW_SIN = new Float64Array(N_FFT >> 1);
for (let k = 0; k < (N_FFT >> 1); k++) {
  const ang = -2.0 * Math.PI * k / N_FFT;
  TW_COS[k] = Math.cos(ang);
  TW_SIN[k] = Math.sin(ang);
}
`;
  const dspHandJs = `
${dspJsSetup}
const COEFFS = new Float64Array([
  0.0674552738890719, 0.1349105477781438, 0.0674552738890719, -1.1429805025399011, 0.4128015980961888,
  0.9230769230769231, -1.7538461538461538, 0.8461538461538461, -1.7538461538461538, 0.7692307692307693,
  0.2928932188134525, 0.5857864376269050, 0.2928932188134525, -0.0, 0.1715728752538099,
  0.8005924034645703, -1.6011848069291406, 0.8005924034645703, -1.5610180758007182, 0.6413515380575631,
]);
function handDsp() {
  for (let i = 0; i < N_AUD; i++) OUT_AUD[i] = SAMPLES[i];
  for (let st = 0; st < 4; st++) {
    const b = st * 5, b0 = COEFFS[b], b1 = COEFFS[b + 1], b2 = COEFFS[b + 2], a1 = COEFFS[b + 3], a2 = COEFFS[b + 4];
    let x1 = 0, x2 = 0, y1 = 0, y2 = 0;
    for (let i = 0; i < N_AUD; i++) {
      const x0 = OUT_AUD[i];
      const y0 = b0 * x0 + b1 * x1 + b2 * x2 - a1 * y1 - a2 * y2;
      x2 = x1; x1 = x0; y2 = y1; y1 = y0; OUT_AUD[i] = y0;
    }
  }
  let energy = 0;
  for (let i = 0; i < N_AUD; i++) energy += OUT_AUD[i] * OUT_AUD[i];
  for (let i = 0; i < N_FFT; i++) { RE[i] = OUT_AUD[i]; IM[i] = 0; }
  let j = 0;
  for (let i = 1; i < N_FFT; i++) {
    let bit = N_FFT >> 1;
    while ((j & bit) !== 0) { j ^= bit; bit >>= 1; }
    j ^= bit;
    if (i < j) { const tr = RE[i]; RE[i] = RE[j]; RE[j] = tr; const ti = IM[i]; IM[i] = IM[j]; IM[j] = ti; }
  }
  for (let len = 2; len <= N_FFT; len <<= 1) {
    const half = len >> 1, step = (N_FFT / len) | 0;
    for (let i = 0; i < N_FFT; i += len) {
      let tw = 0;
      for (let k = 0; k < half; k++) {
        const wr = TW_COS[tw], wi = TW_SIN[tw];
        const u = i + k, v = u + half;
        const vr = RE[v], vi = IM[v];
        const tr = wr * vr - wi * vi, ti = wr * vi + wi * vr;
        const ur = RE[u], ui = IM[u];
        RE[u] = ur + tr; IM[u] = ui + ti; RE[v] = ur - tr; IM[v] = ui - ti;
        tw += step;
      }
    }
  }
  let mag = 0;
  for (let i = 0; i < N_FFT; i++) mag += Math.sqrt(RE[i] * RE[i] + IM[i] * IM[i]);
  return Math.floor(energy) + Math.floor(mag);
}
__bench(handDsp);
`;
  const dspIbxCall = `
${dspJsSetup}
__bench(() => {
  const e = biquadCascade(SAMPLES, OUT_AUD);
  for (let i = 0; i < N_FFT; i++) { RE[i] = OUT_AUD[i]; IM[i] = 0.0; }
  return Math.floor(e) + fftRadix2(RE, IM, TW_COS, TW_SIN);
});
`;
  const dspCMain = `
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#include "audio_biquad_fft.h"
static double now_ms(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec * 1000.0 + ts.tv_nsec * 1e-6; }
int main(void) {
    uint32_t na = 16384, nf = 2048;
    float *samp = (float *)malloc(na * 4), *out = (float *)malloc(na * 4);
    for (uint32_t i = 0; i < na; i++) samp[i] = (float)(sin(i * 0.05) * 0.6 + cos(i * 0.17) * 0.3);
    double *re = (double *)malloc(nf * 8), *im = (double *)malloc(nf * 8);
    double *tc = (double *)malloc((nf / 2) * 8), *ts = (double *)malloc((nf / 2) * 8);
    for (uint32_t k = 0; k < nf / 2; k++) { double ang = -2.0 * M_PI * k / nf; tc[k] = cos(ang); ts[k] = sin(ang); }
    double e = 0.0, m = 0.0; const char *msg = NULL;
    if (audio_biquad_fft_biquadCascade(samp, na, out, na, &e, &msg) != 0u) return 1;
    double times[5]; int64_t ans = 0;
    for (int r = 0; r < 5; r++) {
        double t0 = now_ms();
        if (audio_biquad_fft_biquadCascade(samp, na, out, na, &e, &msg) != 0u) return 1;
        for (uint32_t i = 0; i < nf; i++) { re[i] = (double)out[i]; im[i] = 0.0; }
        if (audio_biquad_fft_fftRadix2(re, nf, im, nf, tc, nf / 2, ts, nf / 2, &m, &msg) != 0u) return 1;
        double t1 = now_ms();
        times[r] = t1 - t0; ans = (int64_t)floor(e) + (int64_t)m;
    }
    for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) if (times[j] < times[i]) { double t = times[i]; times[i] = times[j]; times[j] = t; }
    printf("BENCH ms=%.4f ans=%lld\\n", times[2], (long long)ans);
    return 0;
}
`;
  const dspRust = `
use std::time::Instant;
const COEFFS: [f64; 20] = [
    0.0674552738890719, 0.1349105477781438, 0.0674552738890719, -1.1429805025399011, 0.4128015980961888,
    0.9230769230769231, -1.7538461538461538, 0.8461538461538461, -1.7538461538461538, 0.7692307692307693,
    0.2928932188134525, 0.5857864376269050, 0.2928932188134525, -0.0, 0.1715728752538099,
    0.8005924034645703, -1.6011848069291406, 0.8005924034645703, -1.5610180758007182, 0.6413515380575631,
];
fn main() {
    let (na, nf) = (16384usize, 2048usize);
    let samples: Vec<f32> = (0..na).map(|i| (((i as f64) * 0.05).sin() * 0.6 + ((i as f64) * 0.17).cos() * 0.3) as f32).collect();
    let mut out = vec![0.0f32; na];
    let mut re = vec![0.0f64; nf]; let mut im = vec![0.0f64; nf];
    let tw_cos: Vec<f64> = (0..nf / 2).map(|k| (-2.0 * std::f64::consts::PI * k as f64 / nf as f64).cos()).collect();
    let tw_sin: Vec<f64> = (0..nf / 2).map(|k| (-2.0 * std::f64::consts::PI * k as f64 / nf as f64).sin()).collect();
    let run = |out: &mut [f32], re: &mut [f64], im: &mut [f64]| -> i64 {
        out.copy_from_slice(&samples);
        for st in 0..4 {
            let (b0, b1, b2, a1, a2) = (COEFFS[st*5], COEFFS[st*5+1], COEFFS[st*5+2], COEFFS[st*5+3], COEFFS[st*5+4]);
            let (mut x1, mut x2, mut y1, mut y2) = (0.0, 0.0, 0.0, 0.0);
            for v in out.iter_mut() {
                let x0 = *v as f64;
                let y0 = b0 * x0 + b1 * x1 + b2 * x2 - a1 * y1 - a2 * y2;
                x2 = x1; x1 = x0; y2 = y1; y1 = y0; *v = y0 as f32;
            }
        }
        let energy: f64 = out.iter().map(|&v| { let d = v as f64; d * d }).sum();
        for i in 0..nf { re[i] = out[i] as f64; im[i] = 0.0; }
        let mut j = 0usize;
        for i in 1..nf {
            let mut bit = nf >> 1;
            while (j & bit) != 0 { j ^= bit; bit >>= 1; }
            j ^= bit;
            if i < j { re.swap(i, j); im.swap(i, j); }
        }
        let mut len = 2usize;
        while len <= nf {
            let half = len >> 1; let step = nf / len;
            let mut i = 0usize;
            while i < nf {
                let mut tw = 0usize;
                for k in 0..half {
                    let (wr, wi) = (tw_cos[tw], tw_sin[tw]);
                    let (u, v) = (i + k, i + k + half);
                    let (vr, vi) = (re[v], im[v]);
                    let (tr, ti) = (wr * vr - wi * vi, wr * vi + wi * vr);
                    let (ur, ui) = (re[u], im[u]);
                    re[u] = ur + tr; im[u] = ui + ti; re[v] = ur - tr; im[v] = ui - ti;
                    tw += step;
                }
                i += len;
            }
            len <<= 1;
        }
        let mag: f64 = (0..nf).map(|i| (re[i] * re[i] + im[i] * im[i]).sqrt()).sum();
        energy.floor() as i64 + mag.floor() as i64
    };
    std::hint::black_box(run(&mut out, &mut re, &mut im));
    let mut times = [0.0f64; 5]; let mut ans = 0i64;
    for r in 0..5 {
        let t0 = Instant::now();
        ans = std::hint::black_box(run(&mut out, &mut re, &mut im));
        times[r] = t0.elapsed().as_secs_f64() * 1000.0;
    }
    times.sort_by(f64::total_cmp);
    println!("BENCH ms={:.4} ans={}", times[2], ans);
}
`;

  // 5. spatial-hash-broadphase: 4,096 entities 2D physics broadphase
  const spatJsSetup = `
const N_ENT = 4096;
const PX = new Float32Array(N_ENT);
const PY = new Float32Array(N_ENT);
const RAD = new Float32Array(N_ENT);
let _s = 123456789;
for (let i = 0; i < N_ENT; i++) {
  _s = (Math.imul(_s, 1664525) + 1013904223) >>> 0;
  PX[i] = (_s & 65535) * (1000.0 / 65536.0);
  _s = (Math.imul(_s, 1664525) + 1013904223) >>> 0;
  PY[i] = (_s & 65535) * (1000.0 / 65536.0);
  RAD[i] = 4.0 + (i & 7) * 0.75;
}
const CELL_HEAD = new Int32Array(4096);
const NEXT_ENT = new Int32Array(N_ENT);
const OUT_PAIRS = new Uint16Array(65536);
`;
  const spatHandJs = `
${spatJsSetup}
function handBroadphase() {
  const n = N_ENT, mask = 4095, maxPairs = OUT_PAIRS.length >> 1, inv = 1.0 / 20.0;
  for (let c = 0; c < 4096; c++) CELL_HEAD[c] = -1;
  for (let i = 0; i < n; i++) {
    const cx = Math.floor(PX[i] * inv) | 0, cy = Math.floor(PY[i] * inv) | 0;
    const b = ((Math.imul(cx, 73856093) ^ Math.imul(cy, 19349663)) & mask);
    NEXT_ENT[i] = CELL_HEAD[b]; CELL_HEAD[b] = i;
  }
  let pairs = 0;
  for (let i = 0; i < n; i++) {
    const xi = PX[i], yi = PY[i], ri = RAD[i];
    const cx = Math.floor(xi * inv) | 0, cy = Math.floor(yi * inv) | 0;
    for (let dy = -1; dy <= 1; dy++) {
      for (let dx = -1; dx <= 1; dx++) {
        const b = ((Math.imul(cx + dx, 73856093) ^ Math.imul(cy + dy, 19349663)) & mask);
        let j = CELL_HEAD[b];
        while (j >= 0) {
          if (j > i) {
            const ddx = PX[j] - xi, ddy = PY[j] - yi, rr = ri + RAD[j];
            if (ddx * ddx + ddy * ddy <= rr * rr) {
              if (pairs < maxPairs) { OUT_PAIRS[pairs << 1] = i; OUT_PAIRS[(pairs << 1) | 1] = j; }
              pairs++;
            }
          }
          j = NEXT_ENT[j];
        }
      }
    }
  }
  return pairs;
}
__bench(handBroadphase);
`;
  const spatIbxCall = `
${spatJsSetup}
__bench(() => detectCollisionPairs(PX, PY, RAD, CELL_HEAD, NEXT_ENT, OUT_PAIRS, 1.0 / 20.0));
`;
  const spatCMain = `
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>
#include "spatial_hash_broadphase.h"
static double now_ms(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return ts.tv_sec * 1000.0 + ts.tv_nsec * 1e-6; }
int main(void) {
    uint32_t n = 4096;
    float *px = (float *)malloc(n * 4), *py = (float *)malloc(n * 4), *rad = (float *)malloc(n * 4);
    uint32_t s = 123456789u;
    for (uint32_t i = 0; i < n; i++) {
        s = s * 1664525u + 1013904223u; px[i] = (float)((double)(s & 65535u) * (1000.0 / 65536.0));
        s = s * 1664525u + 1013904223u; py[i] = (float)((double)(s & 65535u) * (1000.0 / 65536.0));
        rad[i] = (float)(4.0 + (double)(i & 7u) * 0.75);
    }
    int32_t *ch = (int32_t *)malloc(4096 * 4), *ne = (int32_t *)malloc(n * 4);
    uint16_t *op = (uint16_t *)malloc(65536 * 2);
    int32_t ans = 0; const char *msg = NULL;
    if (spatial_hash_broadphase_detectCollisionPairs(px, n, py, n, rad, n, ch, 4096u, ne, n, op, 65536u, 1.0 / 20.0, &ans, &msg) != 0u) return 1;
    double times[5];
    for (int r = 0; r < 5; r++) {
        double t0 = now_ms();
        if (spatial_hash_broadphase_detectCollisionPairs(px, n, py, n, rad, n, ch, 4096u, ne, n, op, 65536u, 1.0 / 20.0, &ans, &msg) != 0u) return 1;
        double t1 = now_ms();
        times[r] = t1 - t0;
    }
    for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) if (times[j] < times[i]) { double t = times[i]; times[i] = times[j]; times[j] = t; }
    printf("BENCH ms=%.4f ans=%d\\n", times[2], ans);
    return 0;
}
`;
  const spatRust = `
use std::time::Instant;
fn detect(px: &[f32], py: &[f32], rad: &[f32], head: &mut [i32], next: &mut [i32], out: &mut [u16], inv: f64) -> i32 {
    let n = px.len(); let mask = (head.len() - 1) as i32; let max_pairs = out.len() >> 1;
    head.fill(-1);
    for i in 0..n {
        let cx = (px[i] as f64 * inv).floor() as i32;
        let cy = (py[i] as f64 * inv).floor() as i32;
        let b = ((cx.wrapping_mul(73856093) ^ cy.wrapping_mul(19349663)) & mask) as usize;
        next[i] = head[b]; head[b] = i as i32;
    }
    let mut pairs = 0usize;
    for i in 0..n {
        let (xi, yi, ri) = (px[i] as f64, py[i] as f64, rad[i] as f64);
        let (cx, cy) = ((xi * inv).floor() as i32, (yi * inv).floor() as i32);
        for dy in -1..=1 {
            for dx in -1..=1 {
                let b = (((cx + dx).wrapping_mul(73856093) ^ (cy + dy).wrapping_mul(19349663)) & mask) as usize;
                let mut j = head[b];
                while j >= 0 {
                    let ju = j as usize;
                    if ju > i {
                        let (ddx, ddy, rr) = (px[ju] as f64 - xi, py[ju] as f64 - yi, ri + rad[ju] as f64);
                        if ddx * ddx + ddy * ddy <= rr * rr {
                            if pairs < max_pairs { out[pairs << 1] = i as u16; out[(pairs << 1) | 1] = ju as u16; }
                            pairs += 1;
                        }
                    }
                    j = next[ju];
                }
            }
        }
    }
    pairs as i32
}
fn main() {
    let n = 4096usize;
    let mut px = vec![0.0f32; n]; let mut py = vec![0.0f32; n]; let mut rad = vec![0.0f32; n];
    let mut s = 123456789u32;
    for i in 0..n {
        s = s.wrapping_mul(1664525).wrapping_add(1013904223); px[i] = ((s & 65535) as f64 * (1000.0 / 65536.0)) as f32;
        s = s.wrapping_mul(1664525).wrapping_add(1013904223); py[i] = ((s & 65535) as f64 * (1000.0 / 65536.0)) as f32;
        rad[i] = (4.0 + (i & 7) as f64 * 0.75) as f32;
    }
    let mut head = vec![-1i32; 4096]; let mut next = vec![0i32; n]; let mut out = vec![0u16; 65536];
    std::hint::black_box(detect(&px, &py, &rad, &mut head, &mut next, &mut out, 1.0 / 20.0));
    let mut times = [0.0f64; 5]; let mut ans = 0i32;
    for r in 0..5 {
        let t0 = Instant::now();
        ans = std::hint::black_box(detect(&px, &py, &rad, &mut head, &mut next, &mut out, 1.0 / 20.0));
        times[r] = t0.elapsed().as_secs_f64() * 1000.0;
    }
    times.sort_by(f64::total_cmp);
    println!("BENCH ms={:.4} ans={}", times[2], ans);
}
`;

  return [
    { id: 'fuzzy-bm25-search', stem: 'fuzzy_bm25_search', handJs: bm25HandJsFixed, ibxCall: bm25IbxCall, cMain: bm25CMain, rust: bm25Rust },
    { id: 'binary-crdt-merge', stem: 'binary_crdt_merge', handJs: crdtHandJs, ibxCall: crdtIbxCall, cMain: crdtCMain, rust: crdtRust },
    { id: 'json-token-scan', stem: 'json_token_scan', handJs: jsonHandJs, ibxCall: jsonIbxCall, cMain: jsonCMain, rust: jsonRust },
    { id: 'audio-biquad-fft', stem: 'audio_biquad_fft', handJs: dspHandJs, ibxCall: dspIbxCall, cMain: dspCMain, rust: dspRust },
    { id: 'spatial-hash-broadphase', stem: 'spatial_hash_broadphase', handJs: spatHandJs, ibxCall: spatIbxCall, cMain: spatCMain, rust: spatRust },
  ];
}

function main() {
  const workDir = join(tmpdir(), `ibx_v02_bench_${process.pid}`);
  mkdirSync(workDir, { recursive: true });
  const hasBun = !!which('bun');
  const hasHermes = existsSync(HERMES) && existsSync(HERMESC);
  const results = { meta: { date: new Date().toISOString(), hasHermes, hasBun }, workloads: {} };

  try {
    for (const w of buildWorkloads()) {
      console.log(`\n=== ${w.id} ===`);
      const kdir = join(workDir, w.id);
      const bdir = join(kdir, 'bundle');
      mkdirSync(kdir, { recursive: true });

      const ibxPath = join(KERNELS_DIR, `${w.id}.ibx.ts`);
      const bundleMs = timedCompile(IBEX3C, ['--ibx', ibxPath, '--bundle', bdir]);
      const mjsSrc = readFileSync(join(bdir, `${w.stem}.mjs`), 'utf8');
      const staticLibKib = +(statSync(join(bdir, `lib${w.stem}.a`)).size / 1024).toFixed(1);
      const jsRaw = Buffer.byteLength(mjsSrc, 'utf8');
      const jsBrotli = brotliSize(mjsSrc);

      // 1. ibex-ts-native (linking the exact shipping `lib<stem>.a` from `--bundle`!)
      const cMainPath = join(kdir, 'main.c');
      const cBin = join(kdir, 'ibx_native');
      writeFileSync(cMainPath, w.cMain);
      timedCompile('clang', ['-O3', '-ffp-contract=off', '-fno-fast-math', '-I', join(bdir, 'include', w.stem), cMainPath, join(bdir, `lib${w.stem}.a`), '-lm', '-o', cBin]);

      // 2. rust-opt
      const rsPath = join(kdir, 'bench.rs');
      const rsBin = join(kdir, 'rust_opt');
      writeFileSync(rsPath, w.rust);
      const rustCompileMs = timedCompile('rustc', ['--edition=2024', '-C', 'opt-level=3', '-C', 'lto=fat', rsPath, '-o', rsBin]);

      // 3. Hand-written JS script + ibex3 + ibex3-aot + hermes
      const handScript = jsTimerHeader() + w.handJs;
      const handJsPath = join(kdir, 'hand.mjs');
      writeFileSync(handJsPath, handScript);
      const handIbcPath = join(kdir, 'hand.ibc');
      timedCompile(IBEX3C, [handJsPath, '-o', handIbcPath]);

      const aotBin = join(kdir, 'hand_aot');
      const aotCompileMs = timedCompile(IBEX3C, ['--aot', handJsPath, '-o', aotBin]);

      let hbcPath = null;
      if (hasHermes) {
        hbcPath = join(kdir, 'hand.hbc');
        timedCompile(HERMESC, ['-O', '-emit-binary', '-out', hbcPath, handJsPath]);
      }

      // 4. ibex-ts plain JS + ibex-ts-ibc (stripping `export ` for script runner)
      const ibxScript = jsTimerHeader() + mjsSrc.replace(/^export function /gm, 'function ') + '\n' + w.ibxCall;
      const ibxJsPath = join(kdir, 'ibx_run.mjs');
      const ibxIbcPath = join(kdir, 'ibx_run.ibc');
      writeFileSync(ibxJsPath, ibxScript);
      timedCompile(IBEX3C, [ibxJsPath, '-o', ibxIbcPath]);

      const arms = {};
      const runArm = (name, cmd, args) => {
        const r = runCmd(cmd, args);
        if (r.code !== 0) throw new Error(`${w.id}/${name} failed:\n${r.stderr}\n${r.stdout}`);
        const p = parseBenchOut(r.stdout);
        arms[name] = { ms: +p.ms.toFixed(4), rss_mib: +(r.rss_kib / 1024).toFixed(2), ans: p.ans };
      };

      runArm('ibex-ts-native', cBin, []);
      runArm('rust-opt', rsBin, []);
      runArm('ibex3-aot', aotBin, []);
      if (hasHermes) runArm('hermes', HERMES, [hbcPath]);
      runArm('ibex3', IBEX3, [handIbcPath]);
      runArm('ibex-ts-ibc', IBEX3, [ibxIbcPath]);
      if (hasBun) {
        runArm('ibex-ts-bun', 'bun', [ibxJsPath]);
        runArm('bun', 'bun', [handJsPath]);
      }
      runArm('ibex-ts-node', 'node', [ibxJsPath]);
      runArm('node', 'node', [handJsPath]);

      // Verify bit-identical answers across EVERY arm!
      const expected = arms['ibex-ts-native'].ans;
      for (const [k, v] of Object.entries(arms)) {
        if (v.ans !== expected) {
          throw new Error(`PARITY MISMATCH on ${w.id}: ${k} got ${v.ans}, expected ${expected}`);
        }
      }

      results.workloads[w.id] = {
        bundle_compile_ms: +bundleMs.toFixed(1),
        rust_compile_ms: +rustCompileMs.toFixed(1),
        aot_compile_ms: +aotCompileMs.toFixed(1),
        static_lib_kib: staticLibKib,
        js_raw_bytes: jsRaw,
        js_brotli_bytes: jsBrotli,
        expected,
        arms,
      };
      const nMs = arms['ibex-ts-native'].ms;
      console.log(
        `  ans=${expected} | static=.a ${staticLibKib}KiB | js=${jsBrotli}B brotli | bundle=${bundleMs.toFixed(0)}ms` +
        `\n  ibex-ts=${nMs}ms | rust=${arms['rust-opt'].ms}ms (${(nMs / arms['rust-opt'].ms).toFixed(2)}x)` +
        ` | hermes=${arms.hermes?.ms ?? '-'}ms (${arms.hermes ? (arms.hermes.ms / nMs).toFixed(1) + 'x' : '-'})` +
        ` | aot=${arms['ibex3-aot'].ms}ms (${(arms['ibex3-aot'].ms / nMs).toFixed(1)}x)` +
        ` | ibc=${arms['ibex-ts-ibc'].ms}ms | bun=${arms['ibex-ts-bun']?.ms ?? '-'}ms vs ${arms.bun?.ms ?? '-'}ms` +
        ` | node=${arms['ibex-ts-node'].ms}ms vs ${arms.node.ms}ms`
      );
    }

    const outPath = resolve(import.meta.dirname, 'results-v02-realworld.json');
    writeFileSync(outPath, JSON.stringify(results, null, 2));
    console.log(`\nWrote ${outPath}`);
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
}

main();
