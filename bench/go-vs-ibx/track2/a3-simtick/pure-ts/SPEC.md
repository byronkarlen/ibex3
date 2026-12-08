# a3-simtick: Deterministic 240Hz Entity Simulation & Snapshot Engine

Build a stateful simulation engine running `N` entities for `T` fixed-timestep ticks (`dt = 1.0 / 240.0`,
arena `[0.0, 100.0] x [0.0, 100.0]`), invoking a scenario rule hook every tick and periodically writing
binary snapshots to disk.

## CLI Interface
- Usage: `<bin> [--mode interp|aot] --entities <N> --ticks <T> --snap-dir <dir>`

## Deterministic Entity Initialization (Packed 24-byte AoS: 6 x little-endian `f32`: `x, y, vx, vy, ax, ay`)
Use `xorshift32` starting at `seed = 0x9E3779B9`:
`x ^= x << 13; x ^= x >> 17; x ^= x << 5;`
For each entity `i` in `0..N`:
- `x  = float32(next() % 10000) * 0.01`
- `y  = float32(next() % 10000) * 0.01`
- `vx = (float32(next() % 2000) - 1000.0) * 0.02`
- `vy = (float32(next() % 2000) - 1000.0) * 0.02`
- `ax = (float32(next() % 200) - 100.0) * 0.01`
- `ay = float32(-9.8)`

## Per-Tick Step (measure EACH tick's wall-clock latency in microseconds!)
For tick `t` in `0 .. T`:
1. Physics update (in `f64`, stored back as `f32`, `dt = 1.0/240.0`, `bounds = 100.0`):
   - `vx += ax * dt; vy += ay * dt; x += vx * dt; y += vy * dt;`
   - If `x < 0.0 { x = -x; vx = -vx * 0.9; }` else if `x > 100.0 { x = 200.0 - x; vx = -vx * 0.9; }`
   - If `y < 0.0 { y = -y; vy = -vy * 0.9; }` else if `y > 100.0 { y = 200.0 - y; vy = -vy * 0.9; }`
   - Count 4 quadrants using stored `f32` `(x, y)`: `q = (x >= 50.0 ? 1 : 0) + (y >= 50.0 ? 2 : 0)` -> `q0, q1, q2, q3`.
   - Compute FNV-1a 32-bit hash over the `N * 24` entity buffer bytes (`offset = 2166136261`, `prime = 16777619`).
2. Scenario hook `onTick(tick, q0, q1, q2, q3, hashU32) -> { dax, day, bonus }`:
   - `bonus = (q0 > q3 ? q0 - q3 : q3 - q0) + (q1 > q2 ? q1 - q2 : q2 - q1)`
   - If `(tick % 10) === 0`: `dax = (q0 > q1 ? 0.5 : -0.5)`, `day = (q2 > q3 ? 0.25 : -0.25)`
   - Else: `dax = 0.0, day = 0.0`
   - Accumulate `totalScore += bonus` (64-bit integer).
   - If `dax !== 0.0 || day !== 0.0`: add `dax` to every entity's `ax` and `day` to every entity's `ay` (in `f64`, stored back to `f32`).
3. Snapshots: if `(t + 1) % 200 === 0 || t + 1 === T`, write `<snap-dir>/snap_<t+1>.bin` containing 8-byte LE header (`u32 tick+1, u32 hash`) followed by the raw `N * 24` little-endian bytes.

## Output
Print one line to stdout:
`OK <finalHashHex8> <totalScore> <meanTickUs> <p50Us> <p99Us> <p999Us> <maxUs>`

## Pure-TS Arm (`app.ts`)
- Write a single standalone TypeScript CLI (`app.ts`) targeting `ibex` (`node:fs`, `node:path`, `node:process`, `performance.now()`).
- Verify with `node ../smoke.mjs /Users/ccheever/projects/ibex3/target/release/ibex run app.ts`.
