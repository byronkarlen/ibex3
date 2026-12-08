// Exact3 workload 2: 3-regime damped harmonic oscillator + weighted velocity regression.

export function estimateVelocity(times: In<Float64Array>, heights: In<Float64Array>, now: f64): f64 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates");
  requires(times.length === heights.length);
  let weights: f64 = 0.0;
  let tSum: f64 = 0.0;
  let hSum: f64 = 0.0;
  for (let i: i32 = 0; i < times.length; i++) {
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
  for (let i: i32 = 0; i < times.length; i++) {
    const w: f64 = Math.max(0.0, 1.0 - (now - times[i]) * 0.01);
    const off: f64 = times[i] - now - meanT;
    cov += w * off * (heights[i] - meanH);
    varT += w * off * off;
  }
  return varT > 0.0 ? (1000.0 * cov) / varT : 0.0;
}

export function sampleSpring(
  from: f64,
  to: f64,
  velocity: f64,
  stiffness: f64,
  damping: f64,
  mass: f64,
  rate: f64,
  rest: f64,
  out: Out<Float64Array>,
): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates");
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
    for (let step: i32 = 0; step < out.length; step++) {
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
    for (let step: i32 = 0; step < out.length; step++) {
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
    for (let step: i32 = 0; step < out.length; step++) {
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

export function runSpringSweep(
  times: In<Float64Array>,
  heights: In<Float64Array>,
  out: Out<Float64Array>,
  reps: i32,
): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates");
  requires(times.length === heights.length && reps >= 0);
  let totalFrames: i32 = 0;
  for (let r: i32 = 0; r < reps; r++) {
    const vel: f64 = estimateVelocity(times, heights, 1064.0);
    const damp: f64 = 16.0 + f64(r & 31);
    totalFrames = (totalFrames + sampleSpring(220.0, 80.0, vel, 300.0, damp, 1.0, 240.0, 0.05, out)) | 0;
  }
  return totalFrames;
}
