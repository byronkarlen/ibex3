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

const cases = [
  ["/health", 0],
  ["/v1/events", 1],
  ["/v1/metrics", 2],
  ["/v1/auth/login", 3],
  ["/v2/users/alice_99-x", 4],
  ["/v10/orders/481516", 5],
  ["/static/js/app.min.js", 6],
  ["/static/img/logo.png", 6],
  ["/static/theme.css", 6],
  ["/static/.js", 7],
  ["/v2/orders/abc", 7],
  ["/unknown/path", 7],
];
const enc = new TextEncoder();
const chunks = cases.map(([s]) => enc.encode(s));
const buf = new Uint8Array(chunks.reduce((a, b) => a + b.length, 0));
const starts = new Int32Array(cases.length);
const ends = new Int32Array(cases.length);
let pos = 0;
for (let i = 0; i < chunks.length; i++) {
  starts[i] = pos; buf.set(chunks[i], pos); pos += chunks[i].length; ends[i] = pos;
}
const counts = new Int32Array(8);
const got = mod.classifyPaths(buf, starts, ends, cases.length, counts);
const wantCounts = new Int32Array(8);
let wantSum = 0;
for (let i = 0; i < cases.length; i++) {
  const b = cases[i][1];
  wantCounts[b]++;
  wantSum = (wantSum + Math.imul(i + 1, b + 1)) | 0;
}
assert.deepEqual(Array.from(counts), Array.from(wantCounts));
assert.equal(got, wantSum);
console.log("SMOKE_OK");
