# k3-physics-aos: AoS Particle Physics Integration & Elastic Wall Bounce

Given `n` particles stored in a packed 24-byte-per-particle Array-of-Structures layout of 6 IEEE-754
little-endian `f32` fields: `(x, y, vx, vy, ax, ay)`:
- Run `steps` integration steps with `dt: f64` and box wall `bounds: f64` (`bounds > 0`):
  - For each particle `i` in `0 .. n`:
    1. Load `x, y, vx, vy, ax, ay` widened to `f64`.
    2. `vx = vx + ax * dt; vy = vy + ay * dt;`
    3. `x = x + vx * dt; y = y + vy * dt;`
    4. If `x < 0.0` then `x = -x; vx = -vx * 0.9;` else if `x > bounds` then `x = 2.0 * bounds - x; vx = -vx * 0.9;`.
    5. If `y < 0.0` then `y = -y; vy = -vy * 0.9;` else if `y > bounds` then `y = 2.0 * bounds - y; vy = -vy * 0.9;`.
    6. Store updated `x, y, vx, vy` back to the `f32` particle fields.
- After all `steps`, compute and return the `f64` sum of `(x + y)` over all `n` particles (loading the stored `f32` fields).

## Ibex TS Target (`kernel.ibx.ts`)
Export:
```ts
export function stepParticles(
  buf: InOut<Uint8Array>,
  dt: f64,
  bounds: f64,
  steps: i32,
): f64
```
Requirements:
- Must include `certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact")`.
- Allowed preconditions: `imod(buf.length, 24) === 0 && steps >= 0`.
- Use `openStructView` with layout `[["x","f32"],["y","f32"],["vx","f32"],["vy","f32"],["ax","f32"],["ay","f32"]] as const`.
- Run `node smoke.mjs` to verify certification and exact f32 physics parity.
