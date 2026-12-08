// Exact3 workload 1: 16,384-item virtualized list SumTree index (`bench/gate1-exact3-bench.mjs`).

function splitSum(sums: In<Float64Array>, n: i32, before: f64, after: f64): f64 {
  const l: f64 = sums[(n << 1) | 0];
  if (l === 0.0) return before;
  if (sums[((n << 1) + 1) | 0] === 0.0) return after;
  return Math.min(before + l, after);
}

export function buildSums(heights: In<Float64Array>, sums: InOut<Float64Array>, base: i32): f64 {
  certify("no-alloc", "bit-exact");
  const len: i32 = heights.length;
  for (let i: i32 = 0; i < base; i++) {
    sums[(base + i) | 0] = i < len ? heights[i] : 0.0;
  }
  let n: i32 = (base - 1) | 0;
  while (n >= 1) {
    sums[n] = sums[(n << 1) | 0] + sums[((n << 1) + 1) | 0];
    n = (n - 1) | 0;
  }
  return sums[1];
}

export function setHeight(sums: InOut<Float64Array>, base: i32, idx: i32, h: f64): void {
  certify("no-alloc", "bit-exact");
  let n: i32 = (base + idx) | 0;
  sums[n] = h;
  while (n > 1) {
    n = n >> 1;
    sums[n] = sums[(n << 1) | 0] + sums[((n << 1) + 1) | 0];
  }
}

export function prefixOffset(sums: In<Float64Array>, base: i32, len: i32, end: i32): f64 {
  certify("no-alloc", "bit-exact");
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

export function findOffset(sums: In<Float64Array>, base: i32, len: i32, offset: f64): i32 {
  certify("no-alloc", "bit-exact");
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

export function runBurst(heights: In<Float64Array>, sums: InOut<Float64Array>, base: i32): f64 {
  certify("no-alloc", "bit-exact");
  const len: i32 = heights.length;
  let acc: f64 = buildSums(heights, sums, base);
  for (let k: i32 = 0; k < len; k++) {
    const nh: f64 = 32.0 + f64(((k * 17) | 0) & 63);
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
