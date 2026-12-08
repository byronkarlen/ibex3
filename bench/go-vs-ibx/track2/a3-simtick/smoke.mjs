import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";

const args = process.argv.slice(2);
assert.ok(args.length >= 1, "usage: node smoke.mjs <cmd> [args...]");
const td = fs.mkdtempSync(path.join(os.tmpdir(), "a3-smoke-"));
const stdout = execFileSync(args[0], [...args.slice(1), "--entities", "64", "--ticks", "20", "--snap-dir", td], { encoding: "utf8" }).trim();
const parts = stdout.split(/\s+/);
assert.equal(parts[0], "OK", `bad stdout: ${stdout}`);
assert.match(parts[1], /^[0-9a-f]{8}$/, `bad hash: ${parts[1]}`);
assert.ok(Number(parts[2]) >= 0, `bad score: ${parts[2]}`);
const snap = path.join(td, "snap_20.bin");
assert.ok(fs.existsSync(snap), "missing snap_20.bin");
assert.equal(fs.statSync(snap).size, 8 + 64 * 24);
fs.rmSync(td, { recursive: true, force: true });
console.log("SMOKE_OK", stdout);
