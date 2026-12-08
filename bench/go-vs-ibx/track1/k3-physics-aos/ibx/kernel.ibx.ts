import {
  certify,
  requires,
  imod,
  openStructView,
  type InOut,
  type Value,
  type i32,
  type f64,
} from "@ibex/prelude";

type Particle = Value<{
  readonly x: f64;
  readonly y: f64;
  readonly vx: f64;
  readonly vy: f64;
  readonly ax: f64;
  readonly ay: f64;
}>;

const PARTICLE_LAYOUT = [
  ["x", "f32"],
  ["y", "f32"],
  ["vx", "f32"],
  ["vy", "f32"],
  ["ax", "f32"],
  ["ay", "f32"],
] as const;

export function stepParticles(
  buf: InOut<Uint8Array>,
  dt: f64,
  bounds: f64,
  steps: i32,
): f64 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(imod(buf.length, 24) === 0 && steps >= 0);

  const particles = openStructView<Particle>(buf, PARTICLE_LAYOUT);
  const n: i32 = particles.length;
  const twoBounds: f64 = 2.0 * bounds;

  for (let s: i32 = 0; s < steps; s++) {
    for (let i: i32 = 0; i < n; i++) {
      let x: f64 = particles[i].x;
      let y: f64 = particles[i].y;
      let vx: f64 = particles[i].vx;
      let vy: f64 = particles[i].vy;
      const ax: f64 = particles[i].ax;
      const ay: f64 = particles[i].ay;

      vx = vx + ax * dt;
      vy = vy + ay * dt;
      x = x + vx * dt;
      y = y + vy * dt;

      if (x < 0.0) {
        x = -x;
        vx = -vx * 0.9;
      } else if (x > bounds) {
        x = twoBounds - x;
        vx = -vx * 0.9;
      }

      if (y < 0.0) {
        y = -y;
        vy = -vy * 0.9;
      } else if (y > bounds) {
        y = twoBounds - y;
        vy = -vy * 0.9;
      }

      particles[i].x = x;
      particles[i].y = y;
      particles[i].vx = vx;
      particles[i].vy = vy;
    }
  }

  let sum: f64 = 0.0;
  for (let i: i32 = 0; i < n; i++) {
    sum = sum + (particles[i].x + particles[i].y);
  }
  return sum;
}
