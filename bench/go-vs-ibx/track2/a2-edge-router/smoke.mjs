import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import crypto from "node:crypto";
import http from "node:http";

const args = process.argv.slice(2);
assert.ok(args.length >= 1, "usage: node smoke.mjs <cmd> [args...]");
const SECRET = "bench-secret-key-2026";
const child = spawn(args[0], [...args.slice(1), "--port", "0", "--secret", SECRET], {
  stdio: ["ignore", "pipe", "inherit"],
});

const port = await new Promise((resolve, reject) => {
  let buf = "";
  const timer = setTimeout(() => reject(new Error("timeout waiting for READY")), 10000);
  child.stdout.on("data", (d) => {
    buf += d.toString();
    const m = /READY\s+(\d+)/.exec(buf);
    if (m) { clearTimeout(timer); resolve(Number(m[1])); }
  });
  child.on("exit", (c) => { clearTimeout(timer); reject(new Error(`exited early with ${c}`)); });
});

function req(method, urlPath, body = "", headers = {}) {
  return new Promise((resolve, reject) => {
    const r = http.request({ host: "127.0.0.1", port, method, path: urlPath, headers }, (res) => {
      let data = "";
      res.on("data", (c) => (data += c));
      res.on("end", () => resolve({ status: res.statusCode, body: data }));
    });
    r.on("error", reject);
    if (body) r.write(body);
    r.end();
  });
}

function sign(body) {
  return crypto.createHmac("sha256", SECRET).update(body).digest("hex");
}

try {
  const h = await req("GET", "/health");
  assert.equal(h.status, 200);
  const b1 = '{"event":"charge","amount":1000,"user":"alice"}';
  const r1 = await req("POST", "/webhook/alpha", b1, { "X-Signature": sign(b1), "Content-Type": "application/json" });
  assert.equal(r1.status, 200, r1.body);
  assert.equal(r1.body.trim(), '{"ok":true,"tenant":0,"allow":true,"fee":30,"user":"alice"}');

  const rBad = await req("POST", "/webhook/alpha", b1, { "X-Signature": "0".repeat(64) });
  assert.equal(rBad.status, 401);

  const bRef = '{"event":"refund","amount":500,"user":"bob"}';
  const rBeta = await req("POST", "/webhook/beta", bRef, { "X-Signature": sign(bRef) });
  assert.equal(rBeta.status, 200);
  assert.equal(rBeta.body.trim(), '{"ok":true,"tenant":1,"allow":false,"fee":0,"user":"bob"}');

  // Rate limit on delta (limit = 3)
  const bD = '{"event":"ping","amount":100,"user":"d"}';
  const sigD = sign(bD);
  for (let i = 0; i < 3; i++) assert.equal((await req("POST", "/webhook/delta", bD, { "X-Signature": sigD })).status, 200);
  assert.equal((await req("POST", "/webhook/delta", bD, { "X-Signature": sigD })).status, 429);

  await req("POST", "/__shutdown", "");
  console.log("SMOKE_OK port=" + port);
} finally {
  child.kill("SIGTERM");
}
