import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";

const dir = path.dirname(new URL(import.meta.url).pathname);
const srcPath = path.join(dir, "kernel.ibx.ts");
const outJs = path.join(dir, "out.mjs");
const src = fs.readFileSync(srcPath, "utf8");
for (const tok of ["no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact"]) {
  assert.ok(src.includes(`"${tok}"`), `missing certify facet ${tok}`);
}
execFileSync("/Users/ccheever/projects/ibex3/target/release/ibex3c", ["--ibx", "--verify", srcPath, "--target", "js", "-o", outJs], { stdio: "inherit" });
const mod = await import(`${outJs}?t=${Date.now()}`);

const buf = new Uint8Array(2 * 24);
const f32 = new Float32Array(buf.buffer);
// Particle 0: bounces off x > 10
f32.set([9.5, 5.0, 20.0, -5.0, 0.0, -9.8], 0);
// Particle 1: bounces off y < 0
f32.set([1.0, 0.2, 2.0, -10.0, 1.0, -9.8], 6);

// Reference computation with exact f32 store rounding
const ref = new Float32Array(f32);
for (let s = 0; s < 5; s++) {
  for (let i = 0; i < 2; i++) {
    let x = ref[i*6], y = ref[i*6+1], vx = ref[i*6+2], vy = ref[i*6+3], ax = ref[i*6+4], ay = ref[i*6+5];
    vx = vx + ax * 0.1; vy = vy + ay * 0.1;
    x = x + vx * 0.1; y = y + vy * 0.1;
    if (x < 0) { x = -x; vx = -vx * 0.9; } else if (x > 10) { x = 20 - x; vx = -vx * 0.9; }
    if (y < 0) { y = -y; vy = -vy * 0.9; } else if (y > 10) { y = 20 - y; vy = -vy * 0.9; }
    ref[i*6] = x; ref[i*6+1] = y; ref[i*6+2] = vx; ref[i*6+3] = vy;
  }
}
const want = ref[0] + ref[1] + ref[6] + ref[7];
const got = mod.stepParticles(buf, 0.1, 10.0, 5);
assert.ok(Math.abs(got - want) < 1e-6, `got ${got}, want ${want}`);
console.log("SMOKE_OK");
