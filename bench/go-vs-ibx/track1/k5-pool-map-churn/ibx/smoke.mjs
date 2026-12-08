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

const ops = new Int32Array([
  0, 10, 100,   // upsert 10 -> 100
  0, 20, 200,   // upsert 20 -> 200
  1, 10, 0,     // lookup 10 -> 100
  0, 10, 150,   // update 10 -> 150
  1, 10, 0,     // lookup 10 -> 150
  2, 20, 0,     // delete 20
  1, 20, 0,     // lookup 20 -> miss (-1)
  0, 30, 300,   // upsert 30 -> 300 (reuses slot!)
  1, 30, 0,     // lookup 30 -> 300
]);
const gens = new Int32Array(64);
const freeList = new Int32Array(64);
const slotVals = new Int32Array(64);
const poolState = new Int32Array([0, 0, 0]);
const mapStates = new Uint8Array(128);
const mapKeys = new Int32Array(128);
const mapVals = new Int32Array(128);

const got = mod.runChurnBatch(ops, 9, gens, freeList, slotVals, poolState, mapStates, mapKeys, mapVals, 0);
let want = 0;
for (const v of [100, 150, -1, 300]) want = (Math.imul(want, 31) + v) | 0;
assert.equal(got, want);
assert.equal(poolState[2], 2);
console.log("SMOKE_OK");
