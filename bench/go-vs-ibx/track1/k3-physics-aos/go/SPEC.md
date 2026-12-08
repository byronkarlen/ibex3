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

## Go Target (`kernel.go`)
Write clean idiomatic Go in `package main`:
```go
type Particle struct {
	X, Y, Vx, Vy, Ax, Ay float32
}

func stepParticles(ps []Particle, dt float64, bounds float64, steps int32) float64
```
Run `go test -v ./...` to verify exact output parity.
