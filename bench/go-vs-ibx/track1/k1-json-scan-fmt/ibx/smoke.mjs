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

const lines = [
  '{"lvl":1,"svc":"auth","ms":250,"msg":"debug ok"}',
  '{"svc":"pay","lvl":3,"ms":120,"msg":"slow \\"tx\\""}',
  '{"lvl":2,"ms":45,"svc":"edge","msg":"fast"}',
  '{"ms":99,"lvl":2,"svc":"api-v2","msg":"warn"}',
];
const enc = new TextEncoder();
const chunks = lines.map((l) => enc.encode(l + "\n"));
const total = chunks.reduce((a, b) => a + b.length, 0);
const input = new Uint8Array(total);
const starts = new Int32Array(lines.length);
const ends = new Int32Array(lines.length);
let pos = 0;
for (let i = 0; i < chunks.length; i++) {
  starts[i] = pos;
  input.set(chunks[i], pos);
  ends[i] = pos + chunks[i].length - 1;
  pos += chunks[i].length;
}
const out = new Uint8Array(4096);
const n = mod.filterJsonLogs(input, starts, ends, lines.length, 80, out);
const got = new TextDecoder().decode(out.subarray(0, n));
const want = '{"svc":"pay","ms":120,"lvl":3}\n{"svc":"api-v2","ms":99,"lvl":2}\n';
assert.equal(got, want);
console.log("SMOKE_OK");
