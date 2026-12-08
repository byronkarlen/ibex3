import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";

const args = process.argv.slice(2);
assert.ok(args.length >= 1, "usage: node smoke.mjs <cmd> [args...]");
const td = fs.mkdtempSync(path.join(os.tmpdir(), "a4-smoke-"));
fs.mkdirSync(path.join(td, "sub"), { recursive: true });
fs.writeFileSync(path.join(td, "a.ts"), "export function alphaKernel() { return alpha + beta; }\n");
fs.writeFileSync(path.join(td, "b.md"), "# Beta Guide\nalpha beta beta gamma\n");
fs.writeFileSync(path.join(td, "sub/c.go"), "package main\nfunc gamma() { /* delta */ }\n");
fs.writeFileSync(path.join(td, "ignore.txt"), "alpha beta gamma\n");

const stdout = execFileSync(args[0], [...args.slice(1), td, "alpha,beta"], { encoding: "utf8" }).trim();
const parts = stdout.split(/\s+/);
assert.equal(parts[0], "OK", `bad stdout: ${stdout}`);
assert.equal(Number(parts[1]), 3, `expected 3 files, got ${stdout}`);
assert.ok(Number(parts[2]) >= 10, `expected >=10 tokens, got ${stdout}`);
assert.match(parts[4], /^[0-9a-f]{8}$/, `bad topHash: ${stdout}`);
fs.rmSync(td, { recursive: true, force: true });
console.log("SMOKE_OK", stdout);
