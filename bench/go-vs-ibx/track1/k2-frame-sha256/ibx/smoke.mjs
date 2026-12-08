import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import crypto from "node:crypto";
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

const frames = new Uint8Array(3 * 256);
const dv = new DataView(frames.buffer);
// Frame 0: valid
dv.setUint16(0, 0xCAFE, false); dv.setUint16(2, 0x0007, false); dv.setUint32(4, 42, false);
for (let k = 8; k < 256; k++) frames[k] = (k * 13) & 0xff;
// Frame 1: invalid magic
dv.setUint16(256, 0xBEEF, false); dv.setUint16(258, 1, false); dv.setUint32(260, 99, false);
// Frame 2: valid
dv.setUint16(512, 0xCAFE, false); dv.setUint16(514, 0x0011, false); dv.setUint32(516, 1001, false);
for (let k = 8; k < 256; k++) frames[512 + k] = (k * 29 + 3) & 0xff;

const hexOut = new Uint8Array(3 * 64);
const seqOut = new Uint32Array(3);
const metaOut = new Uint32Array(1);
const sDig = new Uint8Array(32);
const sHex = new Uint8Array(64);
const n = mod.processFrames(frames, 3, hexOut, seqOut, metaOut, sDig, sHex);
assert.equal(n, 2);
assert.equal(seqOut[0], 42);
assert.equal(seqOut[1], 1001);
const d0 = crypto.createHash("sha256").update(frames.subarray(8, 256)).digest();
const d2 = crypto.createHash("sha256").update(frames.subarray(520, 768)).digest();
assert.equal(new TextDecoder().decode(hexOut.subarray(0, 64)), d0.toString("hex"));
assert.equal(new TextDecoder().decode(hexOut.subarray(64, 128)), d2.toString("hex"));
const wantXor = (((d0.readUInt32BE(0) ^ 42 ^ (7 << 16)) >>> 0) ^ ((d2.readUInt32BE(0) ^ 1001 ^ (0x11 << 16)) >>> 0)) >>> 0;
assert.equal(metaOut[0], wantXor);
console.log("SMOKE_OK");
