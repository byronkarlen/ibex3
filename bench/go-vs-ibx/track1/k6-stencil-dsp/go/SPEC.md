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

## Go Target (`kernel.go`)
Write clean idiomatic Go in `package main`:
```go
func stencil2d(src []float64, dst []float64, w int32, h int32) float64
func biquadCascade(inp []float32, out []float32, coeffs []float64, state []float64, n int32) float64
```
Run `go test -v ./...` to verify exact parity.
