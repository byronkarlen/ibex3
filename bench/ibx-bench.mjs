#!/usr/bin/env node
/**
 * Ibex TS (`*.ibx.ts`) cross-engine benchmark suite (LLP 0017).
 *
 * Compares identical algorithms & checked answers across:
 *   - ibex-ts-native  (`ibex3c --target native`, Clang -O3 -ffp-contract=off -fno-fast-math)
 *   - rust-opt        (`rustc -C opt-level=3 -C lto=fat`)
 *   - scriptc         (`scriptc build --optimization speed`, if installed)
 *   - ibex3-aot       (`ibex3c --aot`, untyped .ibc -> C11)
 *   - ibex-ts-bun     (Ibex TS `--target js` plain JS running on Bun JSC)
 *   - bun             (hand-written TS running on Bun JSC)
 *   - ibex-ts-node    (Ibex TS `--target js` plain JS running on Node V8)
 *   - node            (hand-written TS running on Node V8)
 *   - ibex-ts-ibc     (Ibex TS `--target ibc` running on ibex3 interpreter)
 *   - ibex3           (plain JS compiled to .ibc running on ibex3 interpreter)
 *
 * Measures: warm exec time (ms/run), cold wall time (ms), peak RSS (MiB),
 * artifact/binary size (KiB), and AOT compile latency (ms).
 *
 * @ref LLP 0017#phased-verification--benchmarks — cross-engine benchmark matrix
 */

import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, rmSync, statSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';

const ROOT = resolve(import.meta.dirname, '..');
const IBEX3C = resolve(ROOT, 'target/release/ibex3c');
const IBEX3 = resolve(ROOT, 'target/release/ibex3');
const IBEX_AOT_RT = resolve(ROOT, 'target/release/libibex_aot_rt.a');
const SCRIPTC = process.env.SCRIPTC_BIN || '/tmp/ibx_scriptc_bench/node_modules/.bin/scriptc';

function which(cmd) {
  const r = spawnSync('which', [cmd], { encoding: 'utf8' });
  return r.status === 0 ? r.stdout.trim() : null;
}

function median(xs) {
  const s = [...xs].sort((a, b) => a - b);
  return s[Math.floor(s.length / 2)];
}

function runTimed(cmd, args) {
  const isDarwin = process.platform === 'darwin';
  const timeArgs = isDarwin ? ['-l', cmd, ...args] : ['-f', '__RSS__ %M', cmd, ...args];
  const t0 = process.hrtime.bigint();
  const r = spawnSync('/usr/bin/time', timeArgs, { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 });
  const t1 = process.hrtime.bigint();
  let rssKib = 0;
  for (const line of (r.stderr || '').split('\n')) {
    if (isDarwin) {
      const m = /^\s*(\d+)\s+maximum resident set size/.exec(line);
      if (m) rssKib = Math.round(Number(m[1]) / 1024);
    } else {
      const m = /^__RSS__\s+(\d+)/.exec(line);
      if (m) rssKib = Number(m[1]);
    }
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
  return { compile_ms: Number(t1 - t0) / 1e6, stdout: r.stdout, stderr: r.stderr };
}

function buildWorkloads() {
  // 1. m-mandelbrot: 256x256 grid, max 200 iterations (tight unboxed FP loop)
  const mandelbrotIbx = `
// @ibx:require(no-alloc, bounds-eliminated, no-indirect-call)
export function mandelbrot(size: i32, maxIter: i32): i32 {
    let total: i32 = 0;
    const inv: f64 = 1.0 / f64(size);
    for (let py = 0; py < size; py++) {
        const ci: f64 = f64(py) * inv * 2.5 - 1.25;
        for (let px = 0; px < size; px++) {
            const cr: f64 = f64(px) * inv * 3.0 - 2.0;
            let zr: f64 = 0.0;
            let zi: f64 = 0.0;
            let iter: i32 = 0;
            while (iter < maxIter) {
                const zr2: f64 = zr * zr;
                const zi2: f64 = zi * zi;
                if (zr2 + zi2 > 4.0) break;
                zi = 2.0 * zr * zi + ci;
                zr = zr2 - zi2 + cr;
                iter++;
            }
            total = (total + iter) | 0;
        }
    }
    return total;
}

export function benchMain(): i32 {
    return mandelbrot(256, 200);
}
`;
  const mandelbrotTs = `
function mandelbrot(size: number, maxIter: number): number {
    let total = 0;
    const inv = 1.0 / size;
    for (let py = 0; py < size; py++) {
        const ci = py * inv * 2.5 - 1.25;
        for (let px = 0; px < size; px++) {
            const cr = px * inv * 3.0 - 2.0;
            let zr = 0.0;
            let zi = 0.0;
            let iter = 0;
            while (iter < maxIter) {
                const zr2 = zr * zr;
                const zi2 = zi * zi;
                if (zr2 + zi2 > 4.0) break;
                zi = 2.0 * zr * zi + ci;
                zr = zr2 - zi2 + cr;
                iter++;
            }
            total = (total + iter) | 0;
        }
    }
    return total;
}
function benchMain(): number { return mandelbrot(256, 200); }
`;
  const mandelbrotRs = `
#[inline(never)]
fn mandelbrot(size: i32, max_iter: i32) -> i32 {
    let mut total: i32 = 0;
    let inv: f64 = 1.0 / (size as f64);
    for py in 0..size {
        let ci = (py as f64) * inv * 2.5 - 1.25;
        for px in 0..size {
            let cr = (px as f64) * inv * 3.0 - 2.0;
            let mut zr = 0.0f64;
            let mut zi = 0.0f64;
            let mut iter = 0i32;
            while iter < max_iter {
                let zr2 = zr * zr;
                let zi2 = zi * zi;
                if zr2 + zi2 > 4.0 { break; }
                zi = 2.0 * zr * zi + ci;
                zr = zr2 - zi2 + cr;
                iter += 1;
            }
            total = total.wrapping_add(iter);
        }
    }
    total
}
fn bench_main() -> i64 { mandelbrot(std::hint::black_box(256), std::hint::black_box(200)) as i64 }
`;

  // 2. m-fib36: recursive calls
  const fibIbx = `
// @ibx:require(no-alloc, no-indirect-call)
export function fib(n: i32): i32 {
    if (n <= 1) return n;
    return (fib((n - 1) | 0) + fib((n - 2) | 0)) | 0;
}
export function benchMain(): i32 { return fib(36); }
`;
  const fibTs = `
function fib(n: number): number {
    if (n <= 1) return n;
    return (fib(n - 1) + fib(n - 2)) | 0;
}
function benchMain(): number { return fib(36); }
`;
  const fibRs = `
fn fib(n: i32) -> i32 {
    if n <= 1 { return n; }
    fib(n - 1).wrapping_add(fib(n - 2))
}
fn bench_main() -> i64 { fib(std::hint::black_box(36)) as i64 }
`;

  // 3. k-saxpy-1m: 1M Float64Array SAXPY x 10 passes (disjoint-buffers restrict NEON!)
  const saxpyIbx = `
function makeX(n: i32): Float64Array {
    const a = new Float64Array(n);
    for (let i = 0; i < n; i++) a[i] = f64(i & 255) * 0.25;
    return a;
}
function makeY(n: i32): Float64Array {
    const a = new Float64Array(n);
    for (let i = 0; i < n; i++) a[i] = f64((i + 7) & 255) * 0.5;
    return a;
}
const GX: Float64Array = makeX(1000000);
const GY: Float64Array = makeY(1000000);
const GOUT: Float64Array = new Float64Array(1000000);

// @ibx:require(no-alloc, bounds-eliminated, disjoint-buffers, no-indirect-call)
export function saxpy(a: f64, x: Float64Array, y: Float64Array, out: Float64Array): void {
    for (let i = 0; i < x.length; i++) {
        out[i] = a * x[i] + y[i];
    }
}

// @ibx:require(no-alloc, bounds-eliminated, no-indirect-call)
export function sumF64(a: Float64Array): f64 {
    let s: f64 = 0.0;
    for (let i = 0; i < a.length; i++) s += a[i];
    return s;
}

export function benchMain(): f64 {
    for (let r = 0; r < 10; r++) {
        saxpy(2.5, GX, GY, GOUT);
    }
    return sumF64(GOUT);
}
`;
  const saxpyTs = `
const N = 1000000;
const GX = new Float64Array(N);
const GY = new Float64Array(N);
const GOUT = new Float64Array(N);
for (let i = 0; i < N; i++) { GX[i] = (i & 255) * 0.25; GY[i] = ((i + 7) & 255) * 0.5; }
function saxpy(a: number, x: Float64Array, y: Float64Array, out: Float64Array): void {
    for (let i = 0; i < x.length; i++) out[i] = a * x[i] + y[i];
}
function sumF64(a: Float64Array): number {
    let s = 0.0;
    for (let i = 0; i < a.length; i++) s += a[i];
    return s;
}
function benchMain(): number {
    for (let r = 0; r < 10; r++) saxpy(2.5, GX, GY, GOUT);
    return sumF64(GOUT);
}
`;
  const saxpyRs = `
use std::cell::RefCell;
use std::sync::OnceLock;
static GX: OnceLock<Vec<f64>> = OnceLock::new();
static GY: OnceLock<Vec<f64>> = OnceLock::new();
thread_local! {
    static GOUT: RefCell<Vec<f64>> = RefCell::new(vec![0.0f64; 1_000_000]);
}
#[inline(never)]
fn saxpy(a: f64, x: &[f64], y: &[f64], out: &mut [f64]) {
    let n = x.len().min(y.len()).min(out.len());
    for i in 0..n { out[i] = a * x[i] + y[i]; }
}
#[inline(never)]
fn sum_f64(a: &[f64]) -> f64 {
    let mut s = 0.0f64;
    for &v in a { s += v; }
    s
}
fn bench_main() -> f64 {
    let x = GX.get_or_init(|| (0..1_000_000usize).map(|i| ((i & 255) as f64) * 0.25).collect());
    let y = GY.get_or_init(|| (0..1_000_000usize).map(|i| (((i + 7) & 255) as f64) * 0.5).collect());
    GOUT.with(|cell| {
        let mut out = cell.borrow_mut();
        for _ in 0..10 { saxpy(2.5, x, y, &mut out); }
        sum_f64(&out)
    })
}
`;

  // 4. k-u8-16m: 16 MiB Uint8Array checksum (matches ibex3 j7-u8-16m!)
  const u8Ibx = `
function makeU8(n: i32): Uint8Array {
    const a = new Uint8Array(n);
    for (let i = 0; i < n; i++) a[i] = u32((i * 131 + 17) & 255);
    return a;
}
const BUF: Uint8Array = makeU8(16777216);

// @ibx:require(no-alloc, bounds-eliminated, no-indirect-call)
export function checksumU8(a: Uint8Array): u32 {
    let acc: u32 = 0;
    for (let i = 0; i < a.length; i++) {
        acc = (acc + a[i]) >>> 0;
    }
    return acc;
}
export function benchMain(): u32 { return checksumU8(BUF); }
`;
  const u8Ts = `
const BUF = new Uint8Array(16777216);
for (let i = 0; i < BUF.length; i++) BUF[i] = (i * 131 + 17) & 255;
function checksumU8(a: Uint8Array): number {
    let acc = 0;
    for (let i = 0; i < a.length; i++) acc = (acc + a[i]) >>> 0;
    return acc;
}
function benchMain(): number { return checksumU8(BUF); }
`;
  const u8Rs = `
use std::sync::OnceLock;
static BUF: OnceLock<Vec<u8>> = OnceLock::new();
#[inline(never)]
fn checksum_u8(a: &[u8]) -> u32 {
    let mut acc: u32 = 0;
    for &b in a { acc = acc.wrapping_add(b as u32); }
    acc
}
fn bench_main() -> u32 {
    let b = BUF.get_or_init(|| (0..16_777_216usize).map(|i| ((i.wrapping_mul(131).wrapping_add(17)) & 255) as u8).collect());
    checksum_u8(b)
}
`;

  // 5. k-points-dot: j1-style 8192 Point { x, y, z } structs x 50 passes
  const pointsIbx = `
type Point = Value<{ readonly x: f64; readonly y: f64; readonly z: f64 }>;
function makePts(n: i32): ValueArray<Point> {
    const arr = new ValueArray<Point>(n);
    for (let i = 0; i < n; i++) {
        arr.push({
            x: f64((i & 31) + 1),
            y: f64(((i + 1) & 31) + 1),
            z: f64(((i + 2) & 31) + 1),
        });
    }
    return arr;
}
const PTS: ValueArray<Point> = makePts(8192);

// @ibx:require(no-alloc, bounds-eliminated, no-indirect-call)
export function dotAll(pts: ValueArray<Point>): f64 {
    let sum: f64 = 0.0;
    for (let r = 0; r < 50; r++) {
        for (let i = 0; i < pts.length; i++) {
            const p = pts[i];
            sum += p.x * p.y + p.y * p.z + p.z * p.x;
        }
    }
    return sum;
}
export function benchMain(): f64 { return dotAll(PTS); }
`;
  const pointsTs = `
type Point = { readonly x: number; readonly y: number; readonly z: number };
const PTS: Point[] = [];
for (let i = 0; i < 8192; i++) {
    PTS.push({ x: (i & 31) + 1, y: ((i + 1) & 31) + 1, z: ((i + 2) & 31) + 1 });
}
function dotAll(pts: Point[]): number {
    let sum = 0.0;
    for (let r = 0; r < 50; r++) {
        for (let i = 0; i < pts.length; i++) {
            const p = pts[i];
            sum += p.x * p.y + p.y * p.z + p.z * p.x;
        }
    }
    return sum;
}
function benchMain(): number { return dotAll(PTS); }
`;
  const pointsRs = `
use std::sync::OnceLock;
#[repr(C)]
#[derive(Copy, Clone)]
struct Point { x: f64, y: f64, z: f64 }
static PTS: OnceLock<Vec<Point>> = OnceLock::new();
#[inline(never)]
fn dot_all(pts: &[Point]) -> f64 {
    let mut sum = 0.0f64;
    for _ in 0..50 {
        for p in pts { sum += p.x * p.y + p.y * p.z + p.z * p.x; }
    }
    sum
}
fn bench_main() -> f64 {
    let pts = PTS.get_or_init(|| (0..8192usize).map(|i| Point {
        x: ((i & 31) + 1) as f64,
        y: (((i + 1) & 31) + 1) as f64,
        z: (((i + 2) & 31) + 1) as f64,
    }).collect());
    dot_all(pts)
}
`;

  // 6. k-union-ast: 65,536-node discriminated union flat pool x 20 passes
  const unionIbx = `
type Lit = Value<{ readonly kind: 0; readonly val: f64 }>;
type Add = Value<{ readonly kind: 1; readonly a: f64; readonly b: f64 }>;
type Mul = Value<{ readonly kind: 2; readonly a: f64; readonly b: f64 }>;
type Clamp = Value<{ readonly kind: 3; readonly x: f64; readonly lo: f64; readonly hi: f64 }>;
type Op = Lit | Add | Mul | Clamp;

function makeOps(n: i32): ValueArray<Op> {
    const arr = new ValueArray<Op>(n);
    for (let i = 0; i < n; i++) {
        const k: i32 = i & 3;
        const v: f64 = f64((i & 63) + 1) * 0.5;
        if (k === 0) arr.push({ kind: 0, val: v });
        else if (k === 1) arr.push({ kind: 1, a: v, b: 1.25 });
        else if (k === 2) arr.push({ kind: 2, a: v, b: 0.75 });
        else arr.push({ kind: 3, x: v, lo: 5.0, hi: 20.0 });
    }
    return arr;
}
const OPS: ValueArray<Op> = makeOps(65536);

// @ibx:require(no-alloc, bounds-eliminated, no-indirect-call)
export function evalOps(ops: ValueArray<Op>): f64 {
    let acc: f64 = 0.0;
    for (let r = 0; r < 20; r++) {
        for (let i = 0; i < ops.length; i++) {
            const op: Op = ops[i];
            switch (op.kind) {
                case 0: acc += op.val; break;
                case 1: acc += op.a + op.b; break;
                case 2: acc += op.a * op.b; break;
                case 3: acc += Math.min(op.hi, Math.max(op.lo, op.x)); break;
            }
        }
    }
    return acc;
}
export function benchMain(): f64 { return evalOps(OPS); }
`;
  const unionTs = `
type Lit = { readonly kind: 0; readonly val: number };
type Add = { readonly kind: 1; readonly a: number; readonly b: number };
type Mul = { readonly kind: 2; readonly a: number; readonly b: number };
type Clamp = { readonly kind: 3; readonly x: number; readonly lo: number; readonly hi: number };
type Op = Lit | Add | Mul | Clamp;
const OPS: Op[] = [];
for (let i = 0; i < 65536; i++) {
    const k = i & 3;
    const v = ((i & 63) + 1) * 0.5;
    if (k === 0) OPS.push({ kind: 0, val: v });
    else if (k === 1) OPS.push({ kind: 1, a: v, b: 1.25 });
    else if (k === 2) OPS.push({ kind: 2, a: v, b: 0.75 });
    else OPS.push({ kind: 3, x: v, lo: 5.0, hi: 20.0 });
}
function evalOps(ops: Op[]): number {
    let acc = 0.0;
    for (let r = 0; r < 20; r++) {
        for (let i = 0; i < ops.length; i++) {
            const op = ops[i];
            switch (op.kind) {
                case 0: acc += op.val; break;
                case 1: acc += op.a + op.b; break;
                case 2: acc += op.a * op.b; break;
                case 3: acc += Math.min(op.hi, Math.max(op.lo, op.x)); break;
            }
        }
    }
    return acc;
}
function benchMain(): number { return evalOps(OPS); }
`;
  const unionRs = `
use std::sync::OnceLock;
#[derive(Copy, Clone)]
enum Op { Lit(f64), Add(f64, f64), Mul(f64, f64), Clamp(f64, f64, f64) }
static OPS: OnceLock<Vec<Op>> = OnceLock::new();
#[inline(never)]
fn eval_ops(ops: &[Op]) -> f64 {
    let mut acc = 0.0f64;
    for _ in 0..20 {
        for &op in ops {
            match op {
                Op::Lit(v) => acc += v,
                Op::Add(a, b) => acc += a + b,
                Op::Mul(a, b) => acc += a * b,
                Op::Clamp(x, lo, hi) => acc += hi.min(lo.max(x)),
            }
        }
    }
    acc
}
fn bench_main() -> f64 {
    let ops = OPS.get_or_init(|| (0..65536usize).map(|i| {
        let v = ((i & 63) + 1) as f64 * 0.5;
        match i & 3 {
            0 => Op::Lit(v),
            1 => Op::Add(v, 1.25),
            2 => Op::Mul(v, 0.75),
            _ => Op::Clamp(v, 5.0, 20.0),
        }
    }).collect());
    eval_ops(ops)
}
`;

  // 7. k-slab-scan: Zero-copy IBSL v1 TypedSlab scan (65,536 rows x 10 passes)
  // Row layout: { ts: f64 (0..8), flags: u32 (8..12), active: boolean (12..16) }, stride = 16
  // Header=64, dir=65536*24=1572864, rows_offset=64+1572864=1572928, rows=65536*16=1048576, total=2621504
  const slabIbx = `
type MsgRow = Value<{ readonly ts: f64; readonly flags: u32; readonly active: boolean }>;

function writeU32(b: Uint8Array, off: i32, v: u32): void {
    b[off] = v & 255;
    b[(off + 1) | 0] = (v >>> 8) & 255;
    b[(off + 2) | 0] = (v >>> 16) & 255;
    b[(off + 3) | 0] = (v >>> 24) & 255;
}

// Write exact IEEE-754 f64 for positive integer values 1024..2047 (simple exponent=1033, exact bits)
function writeF64Int1024(b: Uint8Array, off: i32, delta: u32): void {
    // val = 1024.0 + delta (0 <= delta < 1024): exp = 1023 + 10 = 1033 (0x409), mantissa top 10 bits = delta
    const hi: u32 = (0x40900000 | ((delta & 1023) << 10)) >>> 0;
    writeU32(b, off, 0);
    writeU32(b, (off + 4) | 0, hi);
}

function buildSlab(n: i32): Uint8Array {
    const dirOff: i32 = 64;
    const rowsOff: i32 = (64 + n * 24) | 0;
    const total: i32 = (rowsOff + n * 16) | 0;
    const b = new Uint8Array(total);
    b[0] = 73; b[1] = 66; b[2] = 83; b[3] = 76; // "IBSL"
    writeU32(b, 4, 1);                          // version = 1
    writeU32(b, 24, u32(n));                    // row_count
    writeU32(b, 28, 16);                        // row_stride = 16
    writeU32(b, 36, u32(dirOff));               // dir_offset
    writeU32(b, 40, u32(rowsOff));              // rows_offset
    writeU32(b, 44, u32(total));                // string_pool_offset
    writeU32(b, 56, u32(total));                // total_bytes lo
    for (let i = 0; i < n; i++) {
        const d: i32 = (dirOff + i * 24) | 0;
        writeU32(b, (d + 8) | 0, u32((i & 127) + 1)); // row_rev lo
        const r: i32 = (rowsOff + i * 16) | 0;
        writeF64Int1024(b, r, u32(i & 1023));         // ts = 1024 + (i & 1023)
        writeU32(b, (r + 8) | 0, u32(i & 3));         // flags
        writeU32(b, (r + 12) | 0, u32((i & 1) === 0 ? 1 : 0)); // active
    }
    return b;
}

const RAW_SLAB: Uint8Array = buildSlab(65536);

// @ibx:require(no-alloc, bounds-eliminated, no-indirect-call)
export function scanSlab(slab: SlabView<MsgRow>): f64 {
    let acc: f64 = 0.0;
    for (let r = 0; r < 10; r++) {
        for (let i = 0; i < slab.length; i++) {
            if (slab.at(i).active && (slab.at(i).flags & 1) === 0) {
                acc += slab.at(i).ts + f64(slab.rowRev(i));
            }
        }
    }
    return acc;
}

export function benchMain(): f64 {
    const slab: SlabView<MsgRow> = openSlab<MsgRow>(RAW_SLAB);
    return scanSlab(slab);
}
`;
  const slabTs = `
const N_ROWS = 65536;
const DIR_OFF = 64;
const ROWS_OFF = 64 + N_ROWS * 24;
const TOTAL = ROWS_OFF + N_ROWS * 16;
const RAW_SLAB = new Uint8Array(TOTAL);
{
    const dv = new DataView(RAW_SLAB.buffer);
    RAW_SLAB[0] = 73; RAW_SLAB[1] = 66; RAW_SLAB[2] = 83; RAW_SLAB[3] = 76;
    dv.setUint32(4, 1, true);
    dv.setUint32(24, N_ROWS, true);
    dv.setUint32(28, 16, true);
    dv.setUint32(36, DIR_OFF, true);
    dv.setUint32(40, ROWS_OFF, true);
    dv.setUint32(44, TOTAL, true);
    dv.setUint32(56, TOTAL, true);
    for (let i = 0; i < N_ROWS; i++) {
        dv.setUint32(DIR_OFF + i * 24 + 8, (i & 127) + 1, true);
        dv.setFloat64(ROWS_OFF + i * 16, 1024.0 + (i & 1023), true);
        dv.setUint32(ROWS_OFF + i * 16 + 8, i & 3, true);
        dv.setUint32(ROWS_OFF + i * 16 + 12, (i & 1) === 0 ? 1 : 0, true);
    }
}
function benchMain(): number {
    const dv = new DataView(RAW_SLAB.buffer, RAW_SLAB.byteOffset, RAW_SLAB.byteLength);
    const len = dv.getUint32(24, true);
    const dirOff = dv.getUint32(36, true);
    const rowsOff = dv.getUint32(40, true);
    const f64 = new Float64Array(RAW_SLAB.buffer, RAW_SLAB.byteOffset + rowsOff, len * 2);
    const u32 = new Uint32Array(RAW_SLAB.buffer, RAW_SLAB.byteOffset + rowsOff, len * 4);
    const dir = new Uint32Array(RAW_SLAB.buffer, RAW_SLAB.byteOffset + dirOff, len * 6);
    let acc = 0.0;
    for (let r = 0; r < 10; r++) {
        for (let i = 0; i < len; i++) {
            if (u32[i * 4 + 3] !== 0 && (u32[i * 4 + 2] & 1) === 0) {
                acc += f64[i * 2] + dir[i * 6 + 2];
            }
        }
    }
    return acc;
}
`;
  const slabRs = `
use std::sync::OnceLock;
static RAW_SLAB: OnceLock<Vec<u8>> = OnceLock::new();
fn build_slab(n: usize) -> Vec<u8> {
    let dir_off = 64usize;
    let rows_off = 64 + n * 24;
    let total = rows_off + n * 16;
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
        let d = dir_off + i * 24;
        b[d + 8..d + 12].copy_from_slice(&(((i & 127) + 1) as u32).to_le_bytes());
        let r = rows_off + i * 16;
        b[r..r + 8].copy_from_slice(&(1024.0 + (i & 1023) as f64).to_le_bytes());
        b[r + 8..r + 12].copy_from_slice(&((i & 3) as u32).to_le_bytes());
        b[r + 12..r + 16].copy_from_slice(&(if (i & 1) == 0 { 1u32 } else { 0u32 }).to_le_bytes());
    }
    b
}
#[inline(never)]
fn scan_slab(raw: &[u8]) -> f64 {
    let len = u32::from_le_bytes(raw[24..28].try_into().unwrap()) as usize;
    let dir_off = u32::from_le_bytes(raw[36..40].try_into().unwrap()) as usize;
    let rows_off = u32::from_le_bytes(raw[40..44].try_into().unwrap()) as usize;
    let rows = &raw[rows_off..rows_off + len * 16];
    let dir = &raw[dir_off..dir_off + len * 24];
    let mut acc = 0.0f64;
    for _ in 0..10 {
        for i in 0..len {
            let r = &rows[i * 16..i * 16 + 16];
            let active = u32::from_le_bytes(r[12..16].try_into().unwrap()) != 0;
            let flags = u32::from_le_bytes(r[8..12].try_into().unwrap());
            if active && (flags & 1) == 0 {
                let ts = f64::from_le_bytes(r[0..8].try_into().unwrap());
                let rev = u32::from_le_bytes(dir[i * 24 + 8..i * 24 + 12].try_into().unwrap());
                acc += ts + rev as f64;
            }
        }
    }
    acc
}
fn bench_main() -> f64 {
    let raw = RAW_SLAB.get_or_init(|| build_slab(65536));
    scan_slab(raw)
}
`;

  // Strip TS type annotations cleanly for plain JS (ibex3 / ibex3-aot)
  const stripTs = (src) => src
    .replace(/^type\s+.*$/gm, '')
    .replace(/:\s*(?:Point|Op)\[\]/g, '')
    .replace(/:\s*(?:number|void|Float64Array|Uint8Array)\b/g, '');

  return [
    { id: 'm-mandelbrot', ibx: mandelbrotIbx, ts: mandelbrotTs, js: stripTs(mandelbrotTs), rs: mandelbrotRs, rsRet: 'i64', warmup: 2, runs: 5, interpRuns: 1 },
    { id: 'm-fib36', ibx: fibIbx, ts: fibTs, js: stripTs(fibTs), rs: fibRs, rsRet: 'i64', warmup: 1, runs: 3, interpRuns: 1 },
    { id: 'k-saxpy-1m', ibx: saxpyIbx, ts: saxpyTs, js: stripTs(saxpyTs), rs: saxpyRs, rsRet: 'f64', warmup: 2, runs: 5, interpRuns: 1 },
    { id: 'k-u8-16m', ibx: u8Ibx, ts: u8Ts, js: stripTs(u8Ts), rs: u8Rs, rsRet: 'u32', warmup: 2, runs: 5, interpRuns: 1 },
    { id: 'k-points-dot', ibx: pointsIbx, ts: pointsTs, js: stripTs(pointsTs), rs: pointsRs, rsRet: 'f64', warmup: 2, runs: 5, interpRuns: 1 },
    { id: 'k-union-ast', ibx: unionIbx, ts: unionTs, js: stripTs(unionTs), rs: unionRs, rsRet: 'f64', warmup: 2, runs: 5, interpRuns: 1 },
    { id: 'k-slab-scan', ibx: slabIbx, ts: slabTs, js: stripTs(slabTs), rs: slabRs, rsRet: 'f64', warmup: 2, runs: 5, interpRuns: 1 },
  ];
}

function wrapJsWarm(src, isIbex, warmup, runs) {
  const now = isIbex
    ? '(typeof __ibex_now_ms === "function" ? __ibex_now_ms() : Date.now())'
    : '(typeof performance !== "undefined" ? performance.now() : Date.now())';
  const emit = isIbex ? 'print' : 'console.log';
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
  return Math.abs(na - nb) <= Math.max(1e-9, Math.abs(na) * 1e-12);
}

function main() {
  const nodeBin = which('node');
  const bunBin = which('bun');
  const rustcBin = which('rustc');
  const hasScriptc = existsSync(SCRIPTC);
  const hasIbex = existsSync(IBEX3) && existsSync(IBEX3C);
  const hasIbexAot = hasIbex && existsSync(IBEX_AOT_RT);

  const engines = [
    'ibex-ts-native',
    ...(rustcBin ? ['rust-opt'] : []),
    ...(hasScriptc ? ['scriptc'] : []),
    ...(hasIbexAot ? ['ibex3-aot'] : []),
    ...(bunBin ? ['ibex-ts-bun', 'bun'] : []),
    ...(nodeBin ? ['ibex-ts-node', 'node'] : []),
    ...(hasIbex ? ['ibex-ts-ibc', 'ibex3'] : []),
  ];

  const workDir = join(tmpdir(), `ibx-bench-${process.pid}`);
  mkdirSync(workDir, { recursive: true });
  const workloads = buildWorkloads();
  const samples = 3;
  const results = {
    meta: { date: new Date().toISOString(), arch: process.arch, platform: process.platform, engines },
    workloads: {},
  };

  console.log(`Ibex TS Cross-Engine Benchmark (${engines.join(', ')})\n`);

  for (const w of workloads) {
    const ibxPath = join(workDir, `${w.id}.ibx.ts`);
    writeFileSync(ibxPath, w.ibx);

    // 1. Verify T0 certification + compile ibex-ts artifacts
    const certRes = spawnSync(IBEX3C, [ibxPath, '--certify-json'], { encoding: 'utf8' });
    if (certRes.status !== 0) {
      throw new Error(`ibex-ts certify failed on ${w.id}:\n${certRes.stdout}\n${certRes.stderr}`);
    }
    const certJson = JSON.parse(certRes.stdout);
    const t0Fns = certJson.functions.filter((f) => f.tier === 'T0').map((f) => f.name);

    const wRes = { t0_functions: t0Fns, expected: null, engines: {} };
    results.workloads[w.id] = wRes;

    const runOne = (eng, cmd, args, compileMs, artifactBytes, skipReason = null) => {
      if (skipReason) {
        wRes.engines[eng] = { skipped: skipReason };
        return;
      }
      const msSamples = [], wallSamples = [], rssSamples = [];
      let ans = null;
      for (let s = 0; s < samples; s++) {
        const r = runTimed(cmd, args);
        if (r.code !== 0) {
          wRes.engines[eng] = { error: (r.stderr || r.stdout).slice(0, 200) };
          return;
        }
        const line = r.stdout.trim().split('\n').pop() || '';
        const parts = line.split(/\s+/);
        if (parts[0] !== 'OK' || parts.length < 3) {
          wRes.engines[eng] = { error: `bad output: ${line}` };
          return;
        }
        ans = parts[1];
        if (wRes.expected === null) wRes.expected = ans;
        else if (!answersMatch(wRes.expected, ans)) {
          throw new Error(`${eng} answer mismatch on ${w.id}: got ${ans}, expected ${wRes.expected}`);
        }
        msSamples.push(Number(parts[2]));
        wallSamples.push(r.wall_ms);
        rssSamples.push(r.rss_kib);
      }
      wRes.engines[eng] = {
        ms: Number(median(msSamples).toFixed(4)),
        wall_ms: Number(median(wallSamples).toFixed(2)),
        rss_kib: median(rssSamples),
        compile_ms: compileMs !== null ? Number(compileMs.toFixed(1)) : null,
        artifact_bytes: artifactBytes,
        answer: ans,
      };
    };

    // ibex-ts-native (-O3)
    const ibxBin = join(workDir, `${w.id}.ibx.bin`);
    const cIbx = timedCompile(IBEX3C, [ibxPath, '--target', 'native', '-o', ibxBin]);
    runOne('ibex-ts-native', ibxBin, ['--warmup', String(w.warmup), '--runs', String(w.runs)], cIbx.compile_ms, statSync(ibxBin).size);

    // Also measure --fast (-O1) compile time on first workload
    const ibxFastBin = join(workDir, `${w.id}.ibx.fast`);
    const cFast = timedCompile(IBEX3C, [ibxPath, '--target', 'native', '--fast', '-o', ibxFastBin]);
    wRes.engines['ibex-ts-native'].fast_compile_ms = Number(cFast.compile_ms.toFixed(1));

    // rust-opt
    if (rustcBin) {
      const rsPath = join(workDir, `${w.id}.rs`);
      const rsBin = join(workDir, `${w.id}.rs.bin`);
      writeFileSync(rsPath, wrapRust(w.rs, w.warmup, w.runs));
      const cRs = timedCompile(rustcBin, ['--edition', '2021', '-C', 'opt-level=3', '-C', 'lto=fat', rsPath, '-o', rsBin]);
      runOne('rust-opt', rsBin, [], cRs.compile_ms, statSync(rsBin).size);
    }

    // scriptc (Vercel Labs 0.5.0)
    if (hasScriptc) {
      const scTsPath = join(workDir, `${w.id}.scriptc.ts`);
      const scBin = join(workDir, `${w.id}.scriptc.bin`);
      writeFileSync(scTsPath, wrapJsWarm(w.ts, false, w.warmup, w.runs));
      try {
        const cSc = timedCompile(SCRIPTC, ['build', scTsPath, '--optimization', 'speed', '-o', scBin]);
        runOne('scriptc', scBin, [], cSc.compile_ms, statSync(scBin).size);
      } catch (e) {
        wRes.engines.scriptc = { error: String(e.message).split('\n').slice(0, 3).join(' | ') };
      }
    }

    // ibex3-aot (untyped .ibc -> C11)
    if (hasIbexAot) {
      const aotJs = join(workDir, `${w.id}.aot.js`);
      const aotBin = join(workDir, `${w.id}.aot.bin`);
      writeFileSync(aotJs, wrapJsWarm(w.js, true, w.warmup, w.runs));
      try {
        const cAot = timedCompile(IBEX3C, ['--aot', aotJs, '-o', aotBin]);
        runOne('ibex3-aot', aotBin, [], cAot.compile_ms, statSync(aotBin).size);
      } catch (e) {
        wRes.engines['ibex3-aot'] = { error: String(e.message).split('\n').slice(0, 3).join(' | ') };
      }
    }

    // ibex-ts --target js (zero-runtime plain JS!)
    const ibxJsRawPath = join(workDir, `${w.id}.ibx.raw.js`);
    const cJs = timedCompile(IBEX3C, [ibxPath, '--target', 'js', '--no-main', '-o', ibxJsRawPath]);
    const ibxJsSrc = spawnSync(IBEX3C, [ibxPath, '--target', 'js', '-o', '-'], { encoding: 'utf8' }).stdout
      .replace(/^export\s+/gm, '');
    const ibxJsWarm = join(workDir, `${w.id}.ibx.warm.mjs`);
    writeFileSync(ibxJsWarm, wrapJsWarm(ibxJsSrc, false, w.warmup, w.runs));

    const tsWarm = join(workDir, `${w.id}.plain.ts`);
    writeFileSync(tsWarm, wrapJsWarm(w.ts, false, w.warmup, w.runs));

    if (bunBin) {
      runOne('ibex-ts-bun', bunBin, ['run', ibxJsWarm], cJs.compile_ms, statSync(ibxJsRawPath).size);
      runOne('bun', bunBin, ['run', tsWarm], null, statSync(tsWarm).size);
    }
    if (nodeBin) {
      runOne('ibex-ts-node', nodeBin, [ibxJsWarm], cJs.compile_ms, statSync(ibxJsRawPath).size);
      runOne('node', nodeBin, [tsWarm], null, statSync(tsWarm).size);
    }

    // ibex-ts-ibc & ibex3 interpreter
    if (hasIbex) {
      const ibxIbcJs = join(workDir, `${w.id}.ibx.ibc.js`);
      const ibxIbc = join(workDir, `${w.id}.ibx.ibc`);
      writeFileSync(ibxIbcJs, wrapJsWarm(ibxJsSrc, true, 0, w.interpRuns));
      const cIbc = timedCompile(IBEX3C, [ibxIbcJs, '-o', ibxIbc]);
      runOne('ibex-ts-ibc', IBEX3, [ibxIbc], cIbc.compile_ms, statSync(ibxIbc).size);

      const plainIbcJs = join(workDir, `${w.id}.plain.ibc.js`);
      const plainIbc = join(workDir, `${w.id}.plain.ibc`);
      writeFileSync(plainIbcJs, wrapJsWarm(w.js, true, 0, w.interpRuns));
      const cPlainIbc = timedCompile(IBEX3C, [plainIbcJs, '-o', plainIbc]);
      runOne('ibex3', IBEX3, [plainIbc], cPlainIbc.compile_ms, statSync(plainIbc).size);
    }

    // Print summary row
    const fmt = (e) => {
      const d = wRes.engines[e];
      if (!d) return '-';
      if (d.error) return 'ERR';
      return `${d.ms.toFixed(2)}ms`;
    };
    console.log(
      `${w.id.padEnd(14)} ` +
      engines.map((e) => `${e}=${fmt(e)}`).join('  '),
    );
  }

  const outPath = resolve(ROOT, 'bench/results-ibx-m5max.json');
  writeFileSync(outPath, JSON.stringify(results, null, 2) + '\n');
  console.log(`\nWrote ${outPath}`);
  rmSync(workDir, { recursive: true, force: true });
}

main();
