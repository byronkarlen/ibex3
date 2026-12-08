# k6-stencil-dsp: 2D 5-Point Stencil + 4-Stage Cascaded Biquad Audio DSP

Implement two numeric bounds-heavy kernels:
1. `stencil2d(src, dst, w, h) -> f64`:
   - `src` and `dst` are flat `w * h` `f64` grids (`w >= 3, h >= 3, len >= w * h`).
   - Copy border cells unchanged (`y == 0 || y == h-1 || x == 0 || x == w-1`: `dst[y*w+x] = src[y*w+x]`).
   - For interior cells (`1 <= y < h - 1`, `1 <= x < w - 1`):
     `dst[y*w+x] = 0.5*src[y*w+x] + 0.125*(src[(y-1)*w+x] + src[(y+1)*w+x] + src[y*w+x-1] + src[y*w+x+1])`.
   - Return the `f64` sum of all `w * h` cells of `dst`.
2. `biquadCascade(inp, out, coeffs, state, n) -> f64`:
   - `inp`, `out`: `f32` audio buffers of length `>= n`.
   - `coeffs`: 20 `f64` values = 4 stages × 5 coeffs `[b0, b1, b2, a1, a2]`.
   - `state`: 8 `f64` values = 4 stages × 2 delay registers `[z1, z2]` (updated in place).
   - For each sample `i` in `0 .. n`:
     - Start with `x = f64(inp[i])`.
     - For each stage `s` in `0..4` (using `b0,b1,b2,a1,a2` and `z1,z2`):
       `y = b0*x + z1; z1 = b1*x - a1*y + z2; z2 = b2*x - a2*y; x = y;`
     - Clamp `x` to `[-1.0, 1.0]`, store `out[i] = f32(x)`, and accumulate `energy += x * x`.
   - Return `energy`.

## Ibex TS Target (`kernel.ibx.ts`)
Export:
```ts
export function stencil2d(
  src: In<Float64Array>,
  dst: Out<Float64Array>,
  w: i32,
  h: i32,
): f64

export function biquadCascade(
  inp: In<Float32Array>,
  out: Out<Float32Array>,
  coeffs: In<Float64Array>,
  state: InOut<Float64Array>,
  n: i32,
): f64
```
Requirements:
- Both exports must include `certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact")`.
- Allowed preconditions:
  - `stencil2d`: `w >= 3 && w <= 4096 && h >= 3 && h <= 4096 && src.length >= w * h && dst.length >= w * h`
  - `biquadCascade`: `n >= 0 && n <= inp.length && n <= out.length && coeffs.length >= 20 && state.length >= 8`
- Run `node smoke.mjs` to verify certification and exact numerical parity.
