import {
  certify,
  requires,
  imod,
  openStructView,
  type InOut,
  type Value,
  type i32,
  type u32,
  type f64,
} from "@ibex/prelude";
import { fnv1a32 } from "@ibex/std/hash";

type Entity = Value<{
  readonly x: f64;
  readonly y: f64;
  readonly vx: f64;
  readonly vy: f64;
  readonly ax: f64;
  readonly ay: f64;
}>;

const ENTITY_LAYOUT = [
  ["x", "f32"],
  ["y", "f32"],
  ["vx", "f32"],
  ["vy", "f32"],
  ["ax", "f32"],
  ["ay", "f32"],
] as const;

export type StepResult = Value<{
  readonly q0: i32;
  readonly q1: i32;
  readonly q2: i32;
  readonly q3: i32;
  readonly hash: u32;
}>;

export function stepPhysics(buf: InOut<Uint8Array>): StepResult {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(imod(buf.length, 24) === 0);

  const view = openStructView<Entity>(buf, ENTITY_LAYOUT);
  const dt: f64 = 1.0 / 240.0;
  let q0: i32 = 0;
  let q1: i32 = 0;
  let q2: i32 = 0;
  let q3: i32 = 0;

  for (let i: i32 = 0; i < view.length; i++) {
    let x: f64 = view[i].x;
    let y: f64 = view[i].y;
    let vx: f64 = view[i].vx;
    let vy: f64 = view[i].vy;
    const ax: f64 = view[i].ax;
    const ay: f64 = view[i].ay;

    vx = vx + ax * dt;
    vy = vy + ay * dt;
    x = x + vx * dt;
    y = y + vy * dt;

    if (x < 0.0) {
      x = -x;
      vx = -vx * 0.9;
    } else if (x > 100.0) {
      x = 200.0 - x;
      vx = -vx * 0.9;
    }

    if (y < 0.0) {
      y = -y;
      vy = -vy * 0.9;
    } else if (y > 100.0) {
      y = 200.0 - y;
      vy = -vy * 0.9;
    }

    view[i].x = x;
    view[i].y = y;
    view[i].vx = vx;
    view[i].vy = vy;

    const sx: f64 = view[i].x;
    const sy: f64 = view[i].y;
    if (sy >= 50.0) {
      if (sx >= 50.0) {
        q3 = (q3 + 1) | 0;
      } else {
        q2 = (q2 + 1) | 0;
      }
    } else {
      if (sx >= 50.0) {
        q1 = (q1 + 1) | 0;
      } else {
        q0 = (q0 + 1) | 0;
      }
    }
  }

  const hash: u32 = fnv1a32(buf, 0, buf.length);
  return { q0, q1, q2, q3, hash };
}

export function applyWind(buf: InOut<Uint8Array>, dax: f64, day: f64): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(imod(buf.length, 24) === 0);

  const view = openStructView<Entity>(buf, ENTITY_LAYOUT);
  for (let i: i32 = 0; i < view.length; i++) {
    view[i].ax = view[i].ax + dax;
    view[i].ay = view[i].ay + day;
  }
  return view.length;
}
