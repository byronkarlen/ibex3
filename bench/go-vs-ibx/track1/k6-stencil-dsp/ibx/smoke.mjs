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

const srcG = new Float64Array([1,2,3,4, 5,10,20,6, 7,30,40,8, 9,10,11,12]);
const dstG = new Float64Array(16);
const sum = mod.stencil2d(srcG, dstG, 4, 4);
assert.ok(Math.abs(dstG[5] - (0.5*10 + 0.125*(2+30+5+20))) < 1e-12);
assert.ok(Math.abs(dstG[0] - 1) < 1e-12);
assert.ok(Math.abs(sum - dstG.reduce((a, b) => a + b, 0)) < 1e-12);

const coeffs = new Float64Array(20);
for (let s = 0; s < 4; s++) coeffs.set([0.25, 0.5, 0.25, -0.2, 0.05], s * 5);
const state = new Float64Array(8);
const inp = new Float32Array([0.5, -0.5, 0.25, 0.8, -0.9, 0.1, 0.0, 0.3]);
const out = new Float32Array(8);
const e = mod.biquadCascade(inp, out, coeffs, state, 8);
assert.ok(e > 0 && Number.isFinite(e));
console.log("SMOKE_OK");
