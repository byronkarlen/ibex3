import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";

const args = process.argv.slice(2);
assert.ok(args.length >= 1, "usage: node smoke.mjs <cmd> [args...]");
const td = fs.mkdtempSync(path.join(os.tmpdir(), "a1-smoke-"));
const inp = path.join(td, "in.ndjson");
const out = path.join(td, "out.json");
const lines = [
  '{"ts":1,"lvl":1,"svc":"auth","path":"/health","ms":12,"msg":"ok"}',
  '{"ts":2,"lvl":3,"svc":"auth","path":"/api/users/42","ms":250,"msg":"err \\"db\\""}',
  '{"ts":3,"lvl":2,"svc":"pay","path":"/api/orders/9","ms":120,"msg":"slow"}',
  '{"ts":4,"lvl":3,"svc":"pay","path":"/api/orders/10","ms":210,"msg":"fail"}',
  '{"ts":5,"lvl":0,"svc":"custom","path":"/misc","ms":5,"msg":"hi"}',
];
fs.writeFileSync(inp, lines.join("\n") + "\n");
const stdout = execFileSync(args[0], [...args.slice(1), inp, out], { encoding: "utf8" }).trim();
const parts = stdout.split(/\s+/);
assert.equal(parts[0], "OK", `bad stdout: ${stdout}`);
const doc = JSON.parse(fs.readFileSync(out, "utf8"));
assert.equal(doc.totalLines, 5);
assert.equal(doc.errLines, 2);
assert.deepEqual(doc.buckets, [1, 1, 2, 1]);
// auth: count=2, err=1 (500), slow=1 (500), totalMs=262 (avg=131>80 => +25), maxMs=250>200 => +50 => score=1500+500+50+25=2075 (crit)
// pay: count=2, err=1 (500), slow=2 (1000), totalMs=330 (avg=165>80 => +25), maxMs=210>200 => +50 => score=1500+1000+50+25=2575 (crit)
// other: count=1, err=0, slow=0, avg=5, max=5 => score=0 (ok)
assert.equal(doc.alertScoreSum, 4650);
assert.equal(Number(parts[1]), 5);
assert.equal(Number(parts[2]), 2);
assert.equal(Number(parts[3]), 4650);
fs.rmSync(td, { recursive: true, force: true });
console.log("SMOKE_OK", stdout);
