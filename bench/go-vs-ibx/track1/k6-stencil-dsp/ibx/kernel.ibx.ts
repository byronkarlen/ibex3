import {
  certify,
  requires,
  invariant,
  decreases,
  type In,
  type Out,
  type InOut,
  type i32,
  type f64,
} from "@ibex/prelude";

export function stencil2d(
  src: In<Float64Array>,
  dst: Out<Float64Array>,
  w: i32,
  h: i32,
): f64 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(
    w >= 3 &&
      w <= 4096 &&
      h >= 3 &&
      h <= 4096 &&
      src.length >= w * h &&
      dst.length >= w * h,
  );

  const total: i32 = w * h;
  const w2: i32 = w + w;
  const w3: i32 = w2 + w;
  const endRow: i32 = total - w;
  if (total < w3 || endRow < 0 || total > src.length || total > dst.length) {
    return 0.0;
  }
  let sum: f64 = 0.0;

  // Top border row (y = 0)
  for (let x: i32 = 0; x < w; x++) {
    const v: f64 = src[x];
    dst[x] = v;
    sum = sum + v;
  }

  // Interior rows (y = 1 .. h - 2)
  let row: i32 = w;
  let nextRow: i32 = w2;

  while (nextRow <= endRow) {
    invariant(w <= row && row + 3 <= nextRow && nextRow <= total);
    decreases(total - nextRow);

    // Left border (x = 0)
    let left: f64 = src[row];
    dst[row] = left;
    sum = sum + left;

    const cStart: i32 = row + 1;
    const cEnd: i32 = nextRow - 1;
    let center: f64 = src[cStart];

    // Interior columns (x = 1 .. w - 2)
    for (let c: i32 = cStart; c < cEnd; c++) {
      const right: f64 = src[c + 1];
      const v: f64 =
        0.5 * center + 0.125 * (src[c - w] + src[c + w] + left + right);
      dst[c] = v;
      sum = sum + v;

      left = center;
      center = right;
    }

    // Right border (x = w - 1)
    dst[cEnd] = center;
    sum = sum + center;

    row = nextRow;
    nextRow = nextRow + w;
  }

  // Bottom border row (y = h - 1)
  for (let k: i32 = endRow; k < total; k++) {
    const v: f64 = src[k];
    dst[k] = v;
    sum = sum + v;
  }

  return sum;
}

export function biquadCascade(
  inp: In<Float32Array>,
  out: Out<Float32Array>,
  coeffs: In<Float64Array>,
  state: InOut<Float64Array>,
  n: i32,
): f64 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(
    n >= 0 &&
      n <= inp.length &&
      n <= out.length &&
      coeffs.length >= 20 &&
      state.length >= 8,
  );

  if (n === 0) {
    return 0.0;
  }

  const b0_0: f64 = coeffs[0];
  const b1_0: f64 = coeffs[1];
  const b2_0: f64 = coeffs[2];
  const a1_0: f64 = coeffs[3];
  const a2_0: f64 = coeffs[4];

  const b0_1: f64 = coeffs[5];
  const b1_1: f64 = coeffs[6];
  const b2_1: f64 = coeffs[7];
  const a1_1: f64 = coeffs[8];
  const a2_1: f64 = coeffs[9];

  const b0_2: f64 = coeffs[10];
  const b1_2: f64 = coeffs[11];
  const b2_2: f64 = coeffs[12];
  const a1_2: f64 = coeffs[13];
  const a2_2: f64 = coeffs[14];

  const b0_3: f64 = coeffs[15];
  const b1_3: f64 = coeffs[16];
  const b2_3: f64 = coeffs[17];
  const a1_3: f64 = coeffs[18];
  const a2_3: f64 = coeffs[19];

  let z1_0: f64 = state[0];
  let z2_0: f64 = state[1];
  let z1_1: f64 = state[2];
  let z2_1: f64 = state[3];
  let z1_2: f64 = state[4];
  let z2_2: f64 = state[5];
  let z1_3: f64 = state[6];
  let z2_3: f64 = state[7];

  let energy: f64 = 0.0;

  for (let i: i32 = 0; i < n; i++) {
    let x: f64 = inp[i];

    // Stage 0
    const y0: f64 = b0_0 * x + z1_0;
    z1_0 = b1_0 * x - a1_0 * y0 + z2_0;
    z2_0 = b2_0 * x - a2_0 * y0;
    x = y0;

    // Stage 1
    const y1: f64 = b0_1 * x + z1_1;
    z1_1 = b1_1 * x - a1_1 * y1 + z2_1;
    z2_1 = b2_1 * x - a2_1 * y1;
    x = y1;

    // Stage 2
    const y2: f64 = b0_2 * x + z1_2;
    z1_2 = b1_2 * x - a1_2 * y2 + z2_2;
    z2_2 = b2_2 * x - a2_2 * y2;
    x = y2;

    // Stage 3
    const y3: f64 = b0_3 * x + z1_3;
    z1_3 = b1_3 * x - a1_3 * y3 + z2_3;
    z2_3 = b2_3 * x - a2_3 * y3;
    x = y3;

    if (x < -1.0) {
      x = -1.0;
    } else if (x > 1.0) {
      x = 1.0;
    }

    out[i] = x;
    energy = energy + x * x;
  }

  state[0] = z1_0;
  state[1] = z2_0;
  state[2] = z1_1;
  state[3] = z2_1;
  state[4] = z1_2;
  state[5] = z2_2;
  state[6] = z1_3;
  state[7] = z2_3;

  return energy;
}
