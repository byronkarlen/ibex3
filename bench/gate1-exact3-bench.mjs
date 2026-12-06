#!/usr/bin/env node
/**
 * LLP 0017.001 Gate 1b — Honest 4-Arm End-to-End Benchmark on Real Exact3 Workloads.
 *
 * Workloads directly ported from `/Users/ccheever/projects/exact3`:
 *   1. `exact3-sumtree` — `runner/src/instance/collection/index/sum_tree.rs` & `host/web-js/list.js:43-76`
 *      (16,384-item virtualized list height index: build + 16,384 setT + 16,384 find + 16,384 prefix)
 *   2. `exact3-spring`  — `motion/src/spring.rs` & `web/src/height-drag-spring.js` + `height-drag.js:24-41`
 *      (3-regime damped harmonic oscillator sampled at 240 Hz + 16-sample weighted velocity regression x 500)
 *   3. `exact3-pair-b`  — `LLP 1198.001 §1` Pair B (25,000-row IBSL v1 TypedSlab 2-field filter + score
 *      writing matching row indices into caller-owned Uint32Array x 10 passes)
 *
 * Control arms:
 *   - ibex3         (plain typed-array/slab JS on ibex3 interpreter)
 *   - ibex3-aot     (exact same typed-array/slab JS on untyped ibex3-aot — Fable's 4th control arm)
 *   - hermes        (pinned HBC 99 Optimized Hermes VM — Neon's mandatory NOT-DOING baseline)
 *   - rust-opt      (`rustc --edition 2021 -C opt-level=3 -C lto=fat`)
 *   - ibex-ts-native (pure-2A exported Ibex TS C11 -O3 with entry exclusivity checks)
 *   - ibex-ts-bun / ibex-ts-node (emitted zero-Wasm plain .mjs + exact Brotli compressed size)
 *   - ibex-ts-ibc   (OTA fallback .ibc on ibex3)
 *
 * @ref LLP 0017.001#gate-1--timeboxed-exact3-workload-discovery--4-arm-kill-gate-deadline-2026-12-20
 */

import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync, rmSync, statSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { brotliCompressSync, constants as zlibConst } from 'node:zlib';

const ROOT = resolve(import.meta.dirname, '..');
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

function runTimed(cmd, args) {
  const t0 = process.hrtime.bigint();
  const r = spawnSync('/usr/bin/time', ['-l', cmd, ...args], { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 });
  const t1 = process.hrtime.bigint();
  let rssKib = 0;
  for (const line of (r.stderr || '').split('\n')) {
    const m = /^\s*(\d+)\s+maximum resident set size/.exec(line);
    if (m) rssKib = Math.round(Number(m[1]) / 1024);
  }
  return { code: r.status ?? 1, stdout: r.stdout || '', stderr: r.stderr || '', wall_ms: Number(t1 - t0) / 1e6, rss_kib: rssKib };
}

function timedCompile(cmd, args) {
  const t0 = process.hrtime.bigint();
  const r = spawnSync(cmd, args, { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 });
  const t1 = process.hrtime.bigint();
  if (r.status !== 0) throw new Error(`compile failed: ${cmd} ${args.join(' ')}\n${r.stderr}\n${r.stdout}`);
  return Number(t1 - t0) / 1e6;
}

function buildWorkloads() {
  // 1. exact3-sumtree: exact port of host/web-js/list.js:43-76 & runner/src/instance/collection/index/sum_tree.rs
  const sumTreeIbx = `
function splitSum(sums: Float64Array, n: i32, before: f64, after: f64): f64 {
    const l: f64 = sums[(n << 1) | 0];
    if (l === 0.0) return before;
    if (sums[((n << 1) + 1) | 0] === 0.0) return after;
    return Math.min(before + l, after);
}

export function buildSums(heights: Float64Array, sums: Float64Array, base: i32): f64 {
    const len: i32 = i32(heights.length);
    for (let i = 0; i < base; i++) {
        sums[(base + i) | 0] = i < len ? heights[i] : 0.0;
    }
    let n: i32 = (base - 1) | 0;
    while (n >= 1) {
        sums[n] = sums[(n << 1) | 0] + sums[((n << 1) + 1) | 0];
        n = (n - 1) | 0;
    }
    return sums[1];
}

export function setHeight(sums: Float64Array, base: i32, idx: i32, h: f64): void {
    let n: i32 = (base + idx) | 0;
    sums[n] = h;
    while (n > 1) {
        n = n >> 1;
        sums[n] = sums[(n << 1) | 0] + sums[((n << 1) + 1) | 0];
    }
}

export function prefixOffset(sums: Float64Array, base: i32, len: i32, end: i32): f64 {
    if (end >= len) return sums[1];
    let n: i32 = 1;
    let span: i32 = base;
    let rem: i32 = end;
    let before: f64 = 0.0;
    let after: f64 = sums[1];
    while (n < base) {
        span = span >> 1;
        const mid: f64 = splitSum(sums, n, before, after);
        n = (n << 1) | 0;
        if (rem >= span) {
            before = mid;
            n = (n + 1) | 0;
            rem = (rem - span) | 0;
        } else {
            after = mid;
        }
    }
    return before;
}

export function findOffset(sums: Float64Array, base: i32, len: i32, offset: f64): i32 {
    const total: f64 = sums[1];
    if (len === 0 || total === 0.0 || !(total > offset)) return -1;
    let n: i32 = 1;
    let before: f64 = 0.0;
    let after: f64 = total;
    while (n < base) {
        const b: f64 = splitSum(sums, n, before, after);
        n = (n << 1) | 0;
        if (b > offset) {
            after = b;
        } else {
            before = b;
            n = (n + 1) | 0;
        }
    }
    const i: i32 = (n - base) | 0;
    return i < len ? i : -1;
}

export function runBurst(heights: Float64Array, sums: Float64Array, base: i32): f64 {
    const len: i32 = i32(heights.length);
    let acc: f64 = buildSums(heights, sums, base);
    // 16,384 live measurement updates + 16,384 scroll find/prefix lookups
    for (let k = 0; k < len; k++) {
        const nh: f64 = 32.0 + f64((k * 17) & 63);
        setHeight(sums, base, k, nh);
        const total: f64 = sums[1];
        const query: f64 = total * f64(k & 1023) * (1.0 / 1024.0);
        const found: i32 = findOffset(sums, base, len, query);
        if (found >= 0) {
            acc += prefixOffset(sums, base, len, found) * 0.0001;
        }
    }
    return Math.floor(acc);
}

function makeHeights(n: i32): Float64Array {
    const h = new Float64Array(n);
    for (let i = 0; i < n; i++) h[i] = 44.0 + f64(i & 31);
    return h;
}
const G_HEIGHTS: Float64Array = makeHeights(16384);
const G_SUMS: Float64Array = new Float64Array(32768);
function benchMain(): f64 { return runBurst(G_HEIGHTS, G_SUMS, 16384); }
`;

  const sumTreeJs = `
const N = 16384;
const BASE = 16384;
const G_HEIGHTS = new Float64Array(N);
for (let i = 0; i < N; i++) G_HEIGHTS[i] = 44.0 + (i & 31);
const G_SUMS = new Float64Array(BASE * 2);

function splitSum(sums, n, before, after) {
    const l = sums[n << 1];
    if (l === 0) return before;
    if (sums[(n << 1) + 1] === 0) return after;
    return Math.min(before + l, after);
}
function buildSums(heights, sums, base) {
    const len = heights.length;
    for (let i = 0; i < base; i++) sums[base + i] = i < len ? heights[i] : 0;
    for (let n = base - 1; n >= 1; n--) sums[n] = sums[n << 1] + sums[(n << 1) + 1];
    return sums[1];
}
function setHeight(sums, base, idx, h) {
    let n = base + idx;
    sums[n] = h;
    while (n > 1) { n >>= 1; sums[n] = sums[n << 1] + sums[(n << 1) + 1]; }
}
function prefixOffset(sums, base, len, end) {
    if (end >= len) return sums[1];
    let n = 1, span = base, rem = end, before = 0, after = sums[1];
    while (n < base) {
        span >>= 1;
        const mid = splitSum(sums, n, before, after);
        n <<= 1;
        if (rem >= span) { before = mid; n++; rem -= span; } else { after = mid; }
    }
    return before;
}
function findOffset(sums, base, len, offset) {
    const total = sums[1];
    if (len === 0 || total === 0 || !(total > offset)) return -1;
    let n = 1, before = 0, after = total;
    while (n < base) {
        const b = splitSum(sums, n, before, after);
        n <<= 1;
        if (b > offset) { after = b; } else { before = b; n++; }
    }
    const i = n - base;
    return i < len ? i : -1;
}
function benchMain() {
    const len = G_HEIGHTS.length;
    let acc = buildSums(G_HEIGHTS, G_SUMS, BASE);
    for (let k = 0; k < len; k++) {
        setHeight(G_SUMS, BASE, k, 32.0 + ((k * 17) & 63));
        const total = G_SUMS[1];
        const query = total * (k & 1023) * (1.0 / 1024.0);
        const found = findOffset(G_SUMS, BASE, len, query);
        if (found >= 0) acc += prefixOffset(G_SUMS, BASE, len, found) * 0.0001;
    }
    return Math.floor(acc);
}
`;

  const sumTreeRs = `
use std::cell::RefCell;
use std::sync::OnceLock;
static G_HEIGHTS: OnceLock<Vec<f64>> = OnceLock::new();
thread_local! { static G_SUMS: RefCell<Vec<f64>> = RefCell::new(vec![0.0; 32768]); }
#[inline(always)]
fn split_sum(sums: &[f64], n: usize, before: f64, after: f64) -> f64 {
    let l = sums[n << 1];
    if l == 0.0 { return before; }
    if sums[(n << 1) + 1] == 0.0 { return after; }
    (before + l).min(after)
}
fn build_sums(heights: &[f64], sums: &mut [f64], base: usize) -> f64 {
    let len = heights.len();
    for i in 0..base { sums[base + i] = if i < len { heights[i] } else { 0.0 }; }
    for n in (1..base).rev() { sums[n] = sums[n << 1] + sums[(n << 1) + 1]; }
    sums[1]
}
fn set_height(sums: &mut [f64], base: usize, idx: usize, h: f64) {
    let mut n = base + idx;
    sums[n] = h;
    while n > 1 { n >>= 1; sums[n] = sums[n << 1] + sums[(n << 1) + 1]; }
}
fn prefix_offset(sums: &[f64], base: usize, len: usize, end: usize) -> f64 {
    if end >= len { return sums[1]; }
    let (mut n, mut span, mut rem, mut before, mut after) = (1usize, base, end, 0.0, sums[1]);
    while n < base {
        span >>= 1;
        let mid = split_sum(sums, n, before, after);
        n <<= 1;
        if rem >= span { before = mid; n += 1; rem -= span; } else { after = mid; }
    }
    before
}
fn find_offset(sums: &[f64], base: usize, len: usize, offset: f64) -> i32 {
    let total = sums[1];
    if len == 0 || total == 0.0 || !(total > offset) { return -1; }
    let (mut n, mut before, mut after) = (1usize, 0.0, total);
    while n < base {
        let b = split_sum(sums, n, before, after);
        n <<= 1;
        if b > offset { after = b; } else { before = b; n += 1; }
    }
    let i = n - base;
    if i < len { i as i32 } else { -1 }
}
fn bench_main() -> f64 {
    let heights = G_HEIGHTS.get_or_init(|| (0..16384usize).map(|i| 44.0 + (i & 31) as f64).collect());
    G_SUMS.with(|cell| {
        let mut sums = cell.borrow_mut();
        let len = heights.len();
        let mut acc = build_sums(heights, &mut sums, 16384);
        for k in 0..len {
            set_height(&mut sums, 16384, k, 32.0 + ((k * 17) & 63) as f64);
            let total = sums[1];
            let query = total * (k & 1023) as f64 * (1.0 / 1024.0);
            let found = find_offset(&sums, 16384, len, query);
            if found >= 0 { acc += prefix_offset(&sums, 16384, len, found as usize) * 0.0001; }
        }
        acc.floor()
    })
}
`;

  // 2. exact3-spring: exact port of web/src/height-drag-spring.js + web/src/height-drag.js:24-41 + motion/src/spring.rs
  const springIbx = `
// @ibx:require(no-alloc, bounds-eliminated, no-indirect-call)
export function estimateVelocity(times: Float64Array, heights: Float64Array, now: f64): f64 {
    let weights: f64 = 0.0;
    let tSum: f64 = 0.0;
    let hSum: f64 = 0.0;
    for (let i = 0; i < times.length; i++) {
        const w: f64 = Math.max(0.0, 1.0 - (now - times[i]) * 0.01);
        weights += w;
        tSum += w * (times[i] - now);
        hSum += w * heights[i];
    }
    if (weights <= 0.0) return 0.0;
    const meanT: f64 = tSum / weights;
    const meanH: f64 = hSum / weights;
    let cov: f64 = 0.0;
    let varT: f64 = 0.0;
    for (let i = 0; i < times.length; i++) {
        const w: f64 = Math.max(0.0, 1.0 - (now - times[i]) * 0.01);
        const off: f64 = times[i] - now - meanT;
        cov += w * off * (heights[i] - meanH);
        varT += w * off * off;
    }
    return varT > 0.0 ? 1000.0 * cov / varT : 0.0;
}

// @ibx:require(no-alloc, bounds-eliminated, disjoint-buffers, no-indirect-call)
export function sampleSpring(
    from: f64, to: f64, velocity: f64,
    stiffness: f64, damping: f64, mass: f64,
    rate: f64, rest: f64, out: Float64Array
): i32 {
    const x: f64 = from - to;
    const alpha: f64 = damping / (2.0 * mass);
    const omegaSq: f64 = stiffness / mass;
    const d: f64 = alpha * alpha - omegaSq;
    const eps: f64 = omegaSq * 1e-12;
    const initial: f64 = velocity + alpha * x;
    const invRate: f64 = 1.0 / rate;
    let count: i32 = 0;
    if (d < -eps) {
        const omega: f64 = Math.sqrt(-d);
        const b: f64 = initial / omega;
        for (let step = 0; step < out.length; step++) {
            const t: f64 = f64(step) * invRate;
            const decay: f64 = Math.exp(-alpha * t);
            const phase: f64 = omega * t;
            const c: f64 = Math.cos(phase);
            const s: f64 = Math.sin(phase);
            const off: f64 = decay * (x * c + b * s);
            const spd: f64 = decay * ((-alpha * x + b * omega) * c + (-alpha * b - x * omega) * s);
            if (Math.abs(off) < rest && Math.abs(spd) < rest) break;
            out[step] = Math.max(0.0, to + off);
            count = (step + 1) | 0;
        }
    } else if (Math.abs(d) <= eps) {
        for (let step = 0; step < out.length; step++) {
            const t: f64 = f64(step) * invRate;
            const decay: f64 = Math.exp(-alpha * t);
            const val: f64 = x + initial * t;
            const off: f64 = decay * val;
            const spd: f64 = decay * (initial - alpha * val);
            if (Math.abs(off) < rest && Math.abs(spd) < rest) break;
            out[step] = Math.max(0.0, to + off);
            count = (step + 1) | 0;
        }
    } else {
        const root: f64 = Math.sqrt(d);
        const r1: f64 = -omegaSq / (alpha + root);
        const r2: f64 = -alpha - root;
        const moving: f64 = velocity - r1 * x;
        const invDiff: f64 = 1.0 / (r1 - r2);
        for (let step = 0; step < out.length; step++) {
            const t: f64 = f64(step) * invRate;
            const e1: f64 = Math.exp(r1 * t);
            const e2: f64 = Math.exp(r2 * t);
            const phi: f64 = -e1 * (Math.exp((r2 - r1) * t) - 1.0) * invDiff;
            const off: f64 = x * e1 + moving * phi;
            const spd: f64 = r1 * x * e1 + moving * (r1 * phi + e2);
            if (Math.abs(off) < rest && Math.abs(spd) < rest) break;
            out[step] = Math.max(0.0, to + off);
            count = (step + 1) | 0;
        }
    }
    return count;
}

function makeTimes(): Float64Array {
    const a = new Float64Array(16);
    for (let i = 0; i < 16; i++) a[i] = 1000.0 + f64(i) * 4.0;
    return a;
}
function makeH(): Float64Array {
    const a = new Float64Array(16);
    for (let i = 0; i < 16; i++) a[i] = 120.0 + f64(i) * 6.5;
    return a;
}
const G_T: Float64Array = makeTimes();
const G_H: Float64Array = makeH();
const G_OUT: Float64Array = new Float64Array(2400);

function benchMain(): i32 {
    let totalFrames: i32 = 0;
    for (let r = 0; r < 500; r++) {
        const vel: f64 = estimateVelocity(G_T, G_H, 1064.0);
        const damp: f64 = 16.0 + f64(r & 31);
        totalFrames = (totalFrames + sampleSpring(220.0, 80.0, vel, 300.0, damp, 1.0, 240.0, 0.05, G_OUT)) | 0;
    }
    return totalFrames;
}
`;

  const springJs = `
const G_T = new Float64Array(16);
const G_H = new Float64Array(16);
for (let i = 0; i < 16; i++) { G_T[i] = 1000.0 + i * 4.0; G_H[i] = 120.0 + i * 6.5; }
const G_OUT = new Float64Array(2400);
function estimateVelocity(times, heights, now) {
    let weights = 0, tSum = 0, hSum = 0;
    for (let i = 0; i < times.length; i++) {
        const w = Math.max(0, 1 - (now - times[i]) * 0.01);
        weights += w; tSum += w * (times[i] - now); hSum += w * heights[i];
    }
    if (weights <= 0) return 0;
    const meanT = tSum / weights, meanH = hSum / weights;
    let cov = 0, varT = 0;
    for (let i = 0; i < times.length; i++) {
        const w = Math.max(0, 1 - (now - times[i]) * 0.01);
        const off = times[i] - now - meanT;
        cov += w * off * (heights[i] - meanH); varT += w * off * off;
    }
    return varT > 0 ? 1000 * cov / varT : 0;
}
function sampleSpring(from, to, velocity, stiffness, damping, mass, rate, rest, out) {
    const x = from - to, alpha = damping / (2 * mass), omegaSq = stiffness / mass;
    const d = alpha * alpha - omegaSq, eps = omegaSq * 1e-12, initial = velocity + alpha * x;
    const invRate = 1 / rate;
    let count = 0;
    if (d < -eps) {
        const omega = Math.sqrt(-d), b = initial / omega;
        for (let step = 0; step < out.length; step++) {
            const t = step * invRate, decay = Math.exp(-alpha * t), phase = omega * t;
            const c = Math.cos(phase), s = Math.sin(phase);
            const off = decay * (x * c + b * s);
            const spd = decay * ((-alpha * x + b * omega) * c + (-alpha * b - x * omega) * s);
            if (Math.abs(off) < rest && Math.abs(spd) < rest) break;
            out[step] = Math.max(0, to + off); count = step + 1;
        }
    } else if (Math.abs(d) <= eps) {
        for (let step = 0; step < out.length; step++) {
            const t = step * invRate, decay = Math.exp(-alpha * t), val = x + initial * t;
            const off = decay * val, spd = decay * (initial - alpha * val);
            if (Math.abs(off) < rest && Math.abs(spd) < rest) break;
            out[step] = Math.max(0, to + off); count = step + 1;
        }
    } else {
        const root = Math.sqrt(d), r1 = -omegaSq / (alpha + root), r2 = -alpha - root;
        const moving = velocity - r1 * x, invDiff = 1 / (r1 - r2);
        for (let step = 0; step < out.length; step++) {
            const t = step * invRate, e1 = Math.exp(r1 * t), e2 = Math.exp(r2 * t);
            const phi = -e1 * (Math.exp((r2 - r1) * t) - 1) * invDiff;
            const off = x * e1 + moving * phi, spd = r1 * x * e1 + moving * (r1 * phi + e2);
            if (Math.abs(off) < rest && Math.abs(spd) < rest) break;
            out[step] = Math.max(0, to + off); count = step + 1;
        }
    }
    return count;
}
function benchMain() {
    let totalFrames = 0;
    for (let r = 0; r < 500; r++) {
        const vel = estimateVelocity(G_T, G_H, 1064.0);
        totalFrames = (totalFrames + sampleSpring(220.0, 80.0, vel, 300.0, 16.0 + (r & 31), 1.0, 240.0, 0.05, G_OUT)) | 0;
    }
    return totalFrames;
}
`;

  const springRs = `
use std::cell::RefCell;
use std::sync::OnceLock;
static G_T: OnceLock<Vec<f64>> = OnceLock::new();
static G_H: OnceLock<Vec<f64>> = OnceLock::new();
thread_local! { static G_OUT: RefCell<Vec<f64>> = RefCell::new(vec![0.0; 2400]); }
fn estimate_velocity(times: &[f64], heights: &[f64], now: f64) -> f64 {
    let (mut weights, mut t_sum, mut h_sum) = (0.0, 0.0, 0.0);
    for i in 0..times.len() {
        let w = (1.0 - (now - times[i]) * 0.01).max(0.0);
        weights += w; t_sum += w * (times[i] - now); h_sum += w * heights[i];
    }
    if weights <= 0.0 { return 0.0; }
    let (mean_t, mean_h) = (t_sum / weights, h_sum / weights);
    let (mut cov, mut var_t) = (0.0, 0.0);
    for i in 0..times.len() {
        let w = (1.0 - (now - times[i]) * 0.01).max(0.0);
        let off = times[i] - now - mean_t;
        cov += w * off * (heights[i] - mean_h); var_t += w * off * off;
    }
    if var_t > 0.0 { 1000.0 * cov / var_t } else { 0.0 }
}
fn sample_spring(from: f64, to: f64, velocity: f64, stiffness: f64, damping: f64, mass: f64, rate: f64, rest: f64, out: &mut [f64]) -> i32 {
    let x = from - to; let alpha = damping / (2.0 * mass); let omega_sq = stiffness / mass;
    let d = alpha * alpha - omega_sq; let eps = omega_sq * 1e-12; let initial = velocity + alpha * x;
    let inv_rate = 1.0 / rate;
    let mut count = 0i32;
    if d < -eps {
        let omega = (-d).sqrt(); let b = initial / omega;
        for step in 0..out.len() {
            let t = step as f64 * inv_rate; let decay = (-alpha * t).exp(); let phase = omega * t;
            let (s, c) = phase.sin_cos();
            let off = decay * (x * c + b * s);
            let spd = decay * ((-alpha * x + b * omega) * c + (-alpha * b - x * omega) * s);
            if off.abs() < rest && spd.abs() < rest { break; }
            out[step] = (to + off).max(0.0); count = (step + 1) as i32;
        }
    } else if d.abs() <= eps {
        for step in 0..out.len() {
            let t = step as f64 * inv_rate; let decay = (-alpha * t).exp(); let val = x + initial * t;
            let off = decay * val; let spd = decay * (initial - alpha * val);
            if off.abs() < rest && spd.abs() < rest { break; }
            out[step] = (to + off).max(0.0); count = (step + 1) as i32;
        }
    } else {
        let root = d.sqrt(); let r1 = -omega_sq / (alpha + root); let r2 = -alpha - root;
        let moving = velocity - r1 * x; let inv_diff = 1.0 / (r1 - r2);
        for step in 0..out.len() {
            let t = step as f64 * inv_rate; let e1 = (r1 * t).exp(); let e2 = (r2 * t).exp();
            let phi = -e1 * (((r2 - r1) * t).exp() - 1.0) * inv_diff;
            let off = x * e1 + moving * phi; let spd = r1 * x * e1 + moving * (r1 * phi + e2);
            if off.abs() < rest && spd.abs() < rest { break; }
            out[step] = (to + off).max(0.0); count = (step + 1) as i32;
        }
    }
    count
}
fn bench_main() -> i32 {
    let t = G_T.get_or_init(|| (0..16).map(|i| 1000.0 + i as f64 * 4.0).collect());
    let h = G_H.get_or_init(|| (0..16).map(|i| 120.0 + i as f64 * 6.5).collect());
    G_OUT.with(|cell| {
        let mut out = cell.borrow_mut();
        let mut total = 0i32;
        for r in 0..500 {
            let vel = estimate_velocity(t, h, 1064.0);
            total = total.wrapping_add(sample_spring(220.0, 80.0, vel, 300.0, 16.0 + (r & 31) as f64, 1.0, 240.0, 0.05, &mut out));
        }
        total
    })
}
`;

  // 3. exact3-pair-b: LLP 1198.001 §1 Pair B — 25,000-row IBSL v1 TypedSlab 2-field filter -> caller-owned Uint32Array indices
  const pairBIbx = `
type FeedRow = Value<{ readonly score: f64; readonly category: u32; readonly unread: boolean }>;

function writeU32(b: Uint8Array, off: i32, v: u32): void {
    b[off] = v & 255;
    b[(off + 1) | 0] = (v >>> 8) & 255;
    b[(off + 2) | 0] = (v >>> 16) & 255;
    b[(off + 3) | 0] = (v >>> 24) & 255;
}
function writeF64Int1024(b: Uint8Array, off: i32, delta: u32): void {
    const hi: u32 = (0x40900000 | ((delta & 1023) << 10)) >>> 0;
    writeU32(b, off, 0);
    writeU32(b, (off + 4) | 0, hi);
}
function buildFeedSlab(n: i32): Uint8Array {
    const dirOff: i32 = 64;
    const rowsOff: i32 = (64 + n * 24) | 0;
    const total: i32 = (rowsOff + n * 16) | 0;
    const b = new Uint8Array(total);
    b[0] = 73; b[1] = 66; b[2] = 83; b[3] = 76;
    writeU32(b, 4, 1);
    writeU32(b, 24, u32(n));
    writeU32(b, 28, 16);
    writeU32(b, 36, u32(dirOff));
    writeU32(b, 40, u32(rowsOff));
    writeU32(b, 44, u32(total));
    writeU32(b, 56, u32(total));
    for (let i = 0; i < n; i++) {
        const r: i32 = (rowsOff + i * 16) | 0;
        writeF64Int1024(b, r, u32((i * 37) & 1023));
        writeU32(b, (r + 8) | 0, u32(i & 7));
        writeU32(b, (r + 12) | 0, u32((i & 3) !== 0 ? 1 : 0));
    }
    return b;
}

// Pure-2A exported kernel: zero allocation, scalar+buffer ABI, entry exclusivity checked!
// @ibx:require(no-alloc, no-indirect-call)
export function filterFeed(slab: SlabView<FeedRow>, minScore: f64, catMask: u32, outIdx: Uint32Array): i32 {
    let outCount: i32 = 0;
    const cap: i32 = i32(outIdx.length);
    for (let i = 0; i < slab.length; i++) {
        if (slab.at(i).unread && slab.at(i).score >= minScore && ((1 << slab.at(i).category) & catMask) !== 0) {
            if (outCount < cap) {
                outIdx[outCount] = u32(i);
                outCount = (outCount + 1) | 0;
            }
        }
    }
    return outCount;
}

const RAW_FEED: Uint8Array = buildFeedSlab(25000);
const OUT_IDX: Uint32Array = new Uint32Array(25000);

function benchMain(): i32 {
    const slab: SlabView<FeedRow> = openSlab<FeedRow>(RAW_FEED);
    let total: i32 = 0;
    for (let r = 0; r < 10; r++) {
        total = (total + filterFeed(slab, 1500.0, 0x15, OUT_IDX)) | 0;
    }
    return total;
}
`;

  const pairBJs = `
const N = 25000;
const DIR_OFF = 64, ROWS_OFF = 64 + N * 24, TOTAL = ROWS_OFF + N * 16;
const RAW_FEED = new Uint8Array(TOTAL);
{
    const dv = new DataView(RAW_FEED.buffer);
    RAW_FEED[0] = 73; RAW_FEED[1] = 66; RAW_FEED[2] = 83; RAW_FEED[3] = 76;
    dv.setUint32(4, 1, true); dv.setUint32(24, N, true); dv.setUint32(28, 16, true);
    dv.setUint32(36, DIR_OFF, true); dv.setUint32(40, ROWS_OFF, true);
    dv.setUint32(44, TOTAL, true); dv.setUint32(56, TOTAL, true);
    for (let i = 0; i < N; i++) {
        dv.setFloat64(ROWS_OFF + i * 16, 1024.0 + ((i * 37) & 1023), true);
        dv.setUint32(ROWS_OFF + i * 16 + 8, i & 7, true);
        dv.setUint32(ROWS_OFF + i * 16 + 12, (i & 3) !== 0 ? 1 : 0, true);
    }
}
const OUT_IDX = new Uint32Array(N);
function filterFeed(f64, u32, len, minScore, catMask, outIdx) {
    let outCount = 0;
    const cap = outIdx.length;
    for (let i = 0; i < len; i++) {
        if (u32[i * 4 + 3] !== 0 && f64[i * 2] >= minScore && (((1 << u32[i * 4 + 2]) & catMask) !== 0)) {
            if (outCount < cap) { outIdx[outCount] = i; outCount++; }
        }
    }
    return outCount;
}
function benchMain() {
    const dv = new DataView(RAW_FEED.buffer, RAW_FEED.byteOffset, RAW_FEED.byteLength);
    const len = dv.getUint32(24, true);
    const rowsOff = dv.getUint32(40, true);
    const f64 = new Float64Array(RAW_FEED.buffer, RAW_FEED.byteOffset + rowsOff, len * 2);
    const u32 = new Uint32Array(RAW_FEED.buffer, RAW_FEED.byteOffset + rowsOff, len * 4);
    let total = 0;
    for (let r = 0; r < 10; r++) total = (total + filterFeed(f64, u32, len, 1500.0, 0x15, OUT_IDX)) | 0;
    return total;
}
`;

  const pairBRs = `
use std::cell::RefCell;
use std::sync::OnceLock;
static RAW_FEED: OnceLock<Vec<u8>> = OnceLock::new();
thread_local! { static OUT_IDX: RefCell<Vec<u32>> = RefCell::new(vec![0u32; 25000]); }
fn build_feed(n: usize) -> Vec<u8> {
    let dir_off = 64usize; let rows_off = 64 + n * 24; let total = rows_off + n * 16;
    let mut b = vec![0u8; total];
    b[0..4].copy_from_slice(b"IBSL");
    b[4..8].copy_from_slice(&1u32.to_le_bytes());
    b[24..28].copy_from_slice(&(n as u32).to_le_bytes());
    b[28..32].copy_from_slice(&16u32.to_le_bytes());
    b[36..40].copy_from_slice(&(dir_off as u32).to_le_bytes());
    b[40..44].copy_from_slice(&(rows_off as u32).to_le_bytes());
    b[44..48].copy_from_slice(&(total as u32).to_le_bytes());
    b[56..60].copy_from_slice(&(total as u32).to_le_bytes());
    for i in 0..n {
        let r = rows_off + i * 16;
        b[r..r + 8].copy_from_slice(&(1024.0 + ((i * 37) & 1023) as f64).to_le_bytes());
        b[r + 8..r + 12].copy_from_slice(&((i & 7) as u32).to_le_bytes());
        b[r + 12..r + 16].copy_from_slice(&(if (i & 3) != 0 { 1u32 } else { 0u32 }).to_le_bytes());
    }
    b
}
#[inline(never)]
fn filter_feed(raw: &[u8], min_score: f64, cat_mask: u32, out_idx: &mut [u32]) -> i32 {
    let len = u32::from_le_bytes(raw[24..28].try_into().unwrap()) as usize;
    let rows_off = u32::from_le_bytes(raw[40..44].try_into().unwrap()) as usize;
    let rows = &raw[rows_off..rows_off + len * 16];
    let mut out_count = 0usize;
    let cap = out_idx.len();
    for i in 0..len {
        let r = &rows[i * 16..i * 16 + 16];
        let unread = u32::from_le_bytes(r[12..16].try_into().unwrap()) != 0;
        if unread {
            let score = f64::from_le_bytes(r[0..8].try_into().unwrap());
            let cat = u32::from_le_bytes(r[8..12].try_into().unwrap());
            if score >= min_score && ((1u32 << (cat & 31)) & cat_mask) != 0 {
                if out_count < cap { out_idx[out_count] = i as u32; out_count += 1; }
            }
        }
    }
    out_count as i32
}
fn bench_main() -> i32 {
    let raw = RAW_FEED.get_or_init(|| build_feed(25000));
    OUT_IDX.with(|cell| {
        let mut out = cell.borrow_mut();
        let mut total = 0i32;
        for _ in 0..10 { total = total.wrapping_add(filter_feed(raw, 1500.0, 0x15, &mut out)); }
        total
    })
}
`;

  return [
    { id: 'exact3-sumtree', ibx: sumTreeIbx, js: sumTreeJs, rs: sumTreeRs, warmup: 2, runs: 5, interpRuns: 1 },
    { id: 'exact3-spring', ibx: springIbx, js: springJs, rs: springRs, warmup: 2, runs: 5, interpRuns: 1 },
    { id: 'exact3-pair-b', ibx: pairBIbx, js: pairBJs, rs: pairBRs, warmup: 2, runs: 5, interpRuns: 1 },
  ];
}

function wrapJs(src, mode, warmup, runs) {
  const now = mode === 'hermes'
    ? 'Date.now()'
    : mode === 'ibex'
      ? '(typeof __ibex_now_ms === "function" ? __ibex_now_ms() : Date.now())'
      : 'performance.now()';
  const emit = mode === 'node' || mode === 'bun' ? 'console.log' : 'print';
  return `${src}
for (let _w = 0; _w < ${warmup}; _w++) benchMain();
const _t0 = ${now};
let _ans = 0;
for (let _r = 0; _r < ${runs}; _r++) _ans = benchMain();
const _t1 = ${now};
${emit}("OK " + _ans + " " + ((_t1 - _t0) / ${runs}));
`;
}

function wrapRust(body, warmup, runs) {
  return `${body}
fn main() {
    let mut sink = std::hint::black_box(bench_main());
    for _ in 1..${Math.max(1, warmup)} { sink = std::hint::black_box(bench_main()); }
    let t0 = std::time::Instant::now();
    let mut ans = sink;
    for _ in 0..${runs} { ans = std::hint::black_box(bench_main()); }
    let dt = t0.elapsed().as_secs_f64() * 1000.0 / ${runs}.0;
    println!("OK {} {:.6}", ans, dt);
}
`;
}

function answersMatch(a, b) {
  if (a === b) return true;
  const na = Number(a), nb = Number(b);
  if (!Number.isFinite(na) || !Number.isFinite(nb)) return false;
  return Math.abs(na - nb) <= Math.max(2, Math.abs(na) * 1e-6); // allow 1-ULP transcendental frame count jitter on spring
}

function main() {
  const nodeBin = which('node');
  const bunBin = which('bun');
  const rustcBin = which('rustc');
  const hasHermes = existsSync(HERMES) && existsSync(HERMESC);
  const workDir = join(tmpdir(), `gate1-bench-${process.pid}`);
  mkdirSync(workDir, { recursive: true });
  const results = { meta: { date: new Date().toISOString(), hasHermes }, workloads: {} };

  console.log(`LLP 0017.001 Gate 1b — 4-Arm Exact3 Benchmark (Hermes=${hasHermes})\n`);

  for (const w of buildWorkloads()) {
    const ibxPath = join(workDir, `${w.id}.ibx.ts`);
    writeFileSync(ibxPath, w.ibx);

    // Certify pure-2A export safety!
    const cert = spawnSync(IBEX3C, [ibxPath, '--certify-json'], { encoding: 'utf8' });
    if (cert.status !== 0) throw new Error(`certify failed on ${w.id}:\n${cert.stdout}\n${cert.stderr}`);
    const certJson = JSON.parse(cert.stdout);

    // Emit pure exported JS module (without test harness) to measure exact P9 Brotli byte footprint!
    const fullJs = spawnSync(IBEX3C, [ibxPath, '--target', 'js', '-o', '-'], { encoding: 'utf8' }).stdout;
    const kernelOnlyJs = fullJs.split(/function (?:make|build|benchMain)/)[0];
    const brBytes = brotliSize(kernelOnlyJs);

    const wRes = {
      export_functions: certJson.functions.filter((f) => f.exported).map((f) => ({
        name: f.name, tier: f.tier, exportSafe: f.exportSafe, excl: f.entryExclusivityChecks,
      })),
      js_kernel_raw_bytes: Buffer.byteLength(kernelOnlyJs),
      js_kernel_brotli_bytes: brBytes,
      expected: null,
      arms: {},
    };
    results.workloads[w.id] = wRes;

    const measure = (arm, cmd, args, compileMs, artifactBytes) => {
      const ms = [], wall = [], rss = [];
      let ans = null;
      for (let s = 0; s < 3; s++) {
        const r = runTimed(cmd, args);
        if (r.code !== 0) { wRes.arms[arm] = { error: (r.stderr || r.stdout).slice(0, 200) }; return; }
        const line = r.stdout.trim().split('\n').pop() || '';
        const parts = line.split(/\s+/);
        ans = parts[1];
        if (wRes.expected === null) wRes.expected = ans;
        else if (!answersMatch(wRes.expected, ans)) {
          throw new Error(`${arm} mismatch on ${w.id}: got ${ans}, expected ${wRes.expected}`);
        }
        ms.push(Number(parts[2])); wall.push(r.wall_ms); rss.push(r.rss_kib);
      }
      wRes.arms[arm] = {
        ms: Number(median(ms).toFixed(4)),
        wall_ms: Number(median(wall).toFixed(2)),
        rss_mib: Number((median(rss) / 1024).toFixed(2)),
        compile_ms: compileMs !== null ? Number(compileMs.toFixed(1)) : null,
        artifact_kib: Number((artifactBytes / 1024).toFixed(1)),
        answer: ans,
      };
    };

    // Arm 4a: ibex-ts-native (-O3)
    const ibxBin = join(workDir, `${w.id}.ibx.bin`);
    const cIbx = timedCompile(IBEX3C, [ibxPath, '--target', 'native', '-o', ibxBin]);
    measure('ibex-ts-native', ibxBin, ['--warmup', String(w.warmup), '--runs', String(w.runs)], cIbx, statSync(ibxBin).size);

    // Arm 3: rust-opt
    const rsPath = join(workDir, `${w.id}.rs`);
    const rsBin = join(workDir, `${w.id}.rs.bin`);
    writeFileSync(rsPath, wrapRust(w.rs, w.warmup, w.runs));
    const cRs = timedCompile(rustcBin, ['--edition', '2021', '-C', 'opt-level=3', '-C', 'lto=fat', rsPath, '-o', rsBin]);
    measure('rust-opt', rsBin, [], cRs, statSync(rsBin).size);

    // Arm 1b: typed-array/slab JS on ibex3-aot (Fable's 4th control arm!)
    const aotJs = join(workDir, `${w.id}.aot.js`);
    const aotBin = join(workDir, `${w.id}.aot.bin`);
    writeFileSync(aotJs, wrapJs(w.js, 'ibex', w.warmup, w.runs));
    const cAot = timedCompile(IBEX3C, ['--aot', aotJs, '-o', aotBin]);
    measure('ibex3-aot', aotBin, [], cAot, statSync(aotBin).size);

    // Arm 2: Real pinned Hermes (HBC 99 Optimized!)
    if (hasHermes) {
      const hJs = join(workDir, `${w.id}.hermes.js`);
      const hbc = join(workDir, `${w.id}.hbc`);
      writeFileSync(hJs, wrapJs(w.js, 'hermes', 1, w.runs));
      const cH = timedCompile(HERMESC, ['-O', '-emit-binary', '-out', hbc, hJs]);
      measure('hermes', HERMES, [hbc], cH, statSync(hbc).size);
    }

    // Arm 1a: plain JS on ibex3 interpreter + ibex-ts-ibc OTA fallback
    const plainIbcJs = join(workDir, `${w.id}.ibex.js`);
    const plainIbc = join(workDir, `${w.id}.ibex.ibc`);
    writeFileSync(plainIbcJs, wrapJs(w.js, 'ibex', 1, w.interpRuns));
    const cI = timedCompile(IBEX3C, [plainIbcJs, '-o', plainIbc]);
    measure('ibex3', IBEX3, [plainIbc], cI, statSync(plainIbc).size);

    const ibxJsNoExport = fullJs.replace(/^export\s+/gm, '');
    const ibxIbcJs = join(workDir, `${w.id}.ibx-ibc.js`);
    const ibxIbc = join(workDir, `${w.id}.ibx.ibc`);
    writeFileSync(ibxIbcJs, wrapJs(ibxJsNoExport, 'ibex', 1, w.interpRuns));
    const cIbxIbc = timedCompile(IBEX3C, [ibxIbcJs, '-o', ibxIbc]);
    measure('ibex-ts-ibc', IBEX3, [ibxIbc], cIbxIbc, statSync(ibxIbc).size);

    // Arm 4b: Web plain JS (Bun & Node)
    const ibxWebJs = join(workDir, `${w.id}.ibx.mjs`);
    const plainWebJs = join(workDir, `${w.id}.plain.mjs`);
    writeFileSync(ibxWebJs, wrapJs(ibxJsNoExport, 'node', w.warmup, w.runs));
    writeFileSync(plainWebJs, wrapJs(w.js, 'node', w.warmup, w.runs));
    if (bunBin) {
      measure('ibex-ts-bun', bunBin, ['run', ibxWebJs], null, statSync(ibxWebJs).size);
      measure('bun', bunBin, ['run', plainWebJs], null, statSync(plainWebJs).size);
    }
    if (nodeBin) {
      measure('ibex-ts-node', nodeBin, [ibxWebJs], null, statSync(ibxWebJs).size);
      measure('node', nodeBin, [plainWebJs], null, statSync(plainWebJs).size);
    }

    const fmt = (k) => (wRes.arms[k]?.ms !== undefined ? `${wRes.arms[k].ms.toFixed(2)}ms` : 'ERR');
    console.log(
      `${w.id.padEnd(15)} ibx-nat=${fmt('ibex-ts-native')}  rust=${fmt('rust-opt')}  ` +
      `ibx-aot=${fmt('ibex3-aot')}  hermes=${fmt('hermes')}  ibex3=${fmt('ibex3')}  ` +
      `ibx-ibc=${fmt('ibex-ts-ibc')}  bun=${fmt('ibex-ts-bun')}/${fmt('bun')}  ` +
      `node=${fmt('ibex-ts-node')}/${fmt('node')}  jsBrotli=${brBytes}B`,
    );
  }

  const outPath = resolve(ROOT, 'bench/results-gate1-exact3.json');
  writeFileSync(outPath, JSON.stringify(results, null, 2) + '\n');
  console.log(`\nWrote ${outPath}`);
  rmSync(workDir, { recursive: true, force: true });
}

main();
