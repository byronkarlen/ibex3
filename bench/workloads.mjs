/**
 * Canonical ibex3 Phase 0 benchmark workloads.
 *
 * Every workload is plain strict JS with a deterministic checked answer printed
 * as `OK <answer>` (or returned via global `benchMain()`). Every engine runs the
 * exact same body on identical inputs.
 *
 * @ref LLP 0001#reference-benchmarks-and-bars — Hermes <= 1.0x boot/exec/RSS bars
 */

function bootBody(numStrings) {
  const lines = ['"use strict";', 'const TABLE = ['];
  for (let i = 0; i < numStrings; i++) {
    const pad = String(i).padStart(4, '0');
    lines.push(`  "ibex3_boot_entry_${pad}_payload_alpha_beta_gamma_delta_epsilon_zeta_eta_theta_iota_kappa_lambda_mu_nu_xi_omicron_pi_rho_sigma",`);
  }
  lines.push('];');
  lines.push('function benchMain() {');
  lines.push('  let sum = 0;');
  lines.push('  for (let i = 0; i < TABLE.length; i++) sum += TABLE[i].length;');
  lines.push('  return sum;');
  lines.push('}');
  const expected = numStrings * 123;
  return { src: lines.join('\n') + '\n', expected: String(expected) };
}

function j1Body(numShapes) {
  const makeObj = (idx) => {
    if (numShapes === 1) return `{ x: ${idx + 1}, y: ${idx + 2}, z: ${idx + 3} }`;
    if (numShapes === 2) {
      return idx % 2 === 0
        ? `{ x: ${idx + 1}, y: ${idx + 2}, z: ${idx + 3} }`
        : `{ a: 1, x: ${idx + 1}, y: ${idx + 2}, z: ${idx + 3} }`;
    }
    const m = idx % 4;
    if (m === 0) return `{ x: ${idx + 1}, y: ${idx + 2}, z: ${idx + 3} }`;
    if (m === 1) return `{ a: 1, x: ${idx + 1}, y: ${idx + 2}, z: ${idx + 3} }`;
    if (m === 2) return `{ a: 1, b: 2, x: ${idx + 1}, y: ${idx + 2}, z: ${idx + 3} }`;
    return `{ a: 1, b: 2, c: 3, x: ${idx + 1}, y: ${idx + 2}, z: ${idx + 3} }`;
  };
  const src = `"use strict";
function makeList(n) {
  const arr = new Array(n);
  for (let i = 0; i < n; i++) {
    const m = i % ${numShapes};
    if (m === 0) arr[i] = { x: (i & 31) + 1, y: ((i + 1) & 31) + 1, z: ((i + 2) & 31) + 1 };
    else if (m === 1) arr[i] = { a: 1, x: (i & 31) + 1, y: ((i + 1) & 31) + 1, z: ((i + 2) & 31) + 1 };
    else if (m === 2) arr[i] = { a: 1, b: 2, x: (i & 31) + 1, y: ((i + 1) & 31) + 1, z: ((i + 2) & 31) + 1 };
    else arr[i] = { a: 1, b: 2, c: 3, x: (i & 31) + 1, y: ((i + 1) & 31) + 1, z: ((i + 2) & 31) + 1 };
  }
  return arr;
}
const ITEMS = makeList(8192);
function dot(o) { return o.x * o.y + o.y * o.z + o.z * o.x; }
function benchMain() {
  let sum = 0;
  for (let r = 0; r < 10; r++) {
    for (let i = 0; i < ITEMS.length; i++) {
      sum += dot(ITEMS[i]);
    }
  }
  return sum;
}
`;
  void makeObj;
  let sum = 0;
  for (let r = 0; r < 10; r++) {
    for (let i = 0; i < 8192; i++) {
      const x = (i & 31) + 1;
      const y = ((i + 1) & 31) + 1;
      const z = ((i + 2) & 31) + 1;
      sum += x * y + y * z + z * x;
    }
  }
  return { src, expected: String(sum) };
}

function j3JsonBody(mb) {
  const count = mb * 4096;
  const src = `"use strict";
const SEED_ROWS = [];
for (let i = 0; i < ${count}; i++) {
  SEED_ROWS.push({
    id: i,
    name: "station_entry_" + i + "_caltrain_express",
    active: (i & 1) === 0,
    score: (i * 17) % 1000,
    tags: ["north", "local", "zone_" + (i & 7)],
    meta: { platform: (i & 3) + 1, minute: i % 60 }
  });
}
const SEED_JSON = JSON.stringify(SEED_ROWS);
function benchMain() {
  const parsed = JSON.parse(SEED_JSON);
  const out = JSON.stringify(parsed);
  return out.length === SEED_JSON.length ? parsed.length : -1;
}
`;
  return { src, expected: String(count) };
}

function j4SchemaBody() {
  const src = `"use strict";
function vStr(min, max) {
  return (v, path) => {
    if (typeof v !== "string" || v.length < min || v.length > max) return { ok: false, path };
    return { ok: true, value: v };
  };
}
function vNum(min, max) {
  return (v, path) => {
    if (typeof v !== "number" || v < min || v > max) return { ok: false, path };
    return { ok: true, value: v };
  };
}
function vBool() {
  return (v, path) => {
    if (typeof v !== "boolean") return { ok: false, path };
    return { ok: true, value: v };
  };
}
function vObj(shape) {
  const keys = Object.keys(shape);
  return (v, path) => {
    if (typeof v !== "object" || v === null) return { ok: false, path };
    const out = {};
    for (let i = 0; i < keys.length; i++) {
      const k = keys[i];
      const r = shape[k](v[k], path + "." + k);
      if (!r.ok) return r;
      out[k] = r.value;
    }
    return { ok: true, value: out };
  };
}
const Schema = vObj({
  id: vNum(0, 1000000),
  name: vStr(3, 64),
  active: vBool(),
  meta: vObj({ platform: vNum(1, 16), minute: vNum(0, 59), code: vStr(2, 16) }),
});
const RECORDS = new Array(10000);
for (let i = 0; i < 10000; i++) {
  RECORDS[i] = {
    id: i,
    name: "train_" + i,
    active: (i & 1) === 0,
    meta: { platform: (i & 7) + 1, minute: i % 60, code: "CT" + (i & 15) },
  };
}
function benchMain() {
  let okCount = 0;
  let idSum = 0;
  for (let i = 0; i < RECORDS.length; i++) {
    const r = Schema(RECORDS[i], "root");
    if (r.ok) {
      okCount++;
      idSum += r.value.id + r.value.meta.platform;
    }
  }
  return okCount * 100000000 + idSum;
}
`;
  let idSum = 0;
  for (let i = 0; i < 10000; i++) idSum += i + (i & 7) + 1;
  return { src, expected: String(10000 * 100000000 + idSum) };
}

function j5GenBody() {
  const src = `"use strict";
function* pipeline(n) {
  let acc = 0;
  for (let i = 0; i < n; i++) {
    const step = yield { tag: "inc", delta: (i & 7) + 1, idx: i };
    acc += step;
  }
  return acc;
}
function runEffect(gen) {
  let nextVal = 0;
  while (true) {
    const res = gen.next(nextVal);
    if (res.done) return res.value;
    nextVal = res.value.delta + (res.value.idx & 1);
  }
}
function benchMain() {
  return runEffect(pipeline(10000));
}
`;
  let acc = 0;
  for (let i = 0; i < 10000; i++) acc += ((i & 7) + 1) + (i & 1);
  return { src, expected: String(acc) };
}

function j6MarkedBody() {
  const src = `"use strict";
const DOC_LINES = [];
for (let i = 0; i < 400; i++) {
  DOC_LINES.push("## Section " + i + " — Overview");
  DOC_LINES.push("This has **bold_" + i + "** and *italic_" + i + "* and \`code_" + i + "\` plus [link](https://expo.dev/" + i + ").");
  DOC_LINES.push("- item " + i + " value=" + (i * 7));
}
const MD = DOC_LINES.join("\\n");
const RE_HEADING = /^##\\s+(.+)$/gm;
const RE_BOLD = /\\*\\*([^*]+)\\*\\*/g;
const RE_ITALIC = /\\*([^*]+)\\*/g;
const RE_CODE = /\`([^\`]+)\`/g;
const RE_LINK = /\\[([^\\]]+)\\]\\(([^)]+)\\)/g;
function benchMain() {
  let html = MD.replace(RE_HEADING, "<h2>$1</h2>");
  html = html.replace(RE_BOLD, "<strong>$1</strong>");
  html = html.replace(RE_ITALIC, "<em>$1</em>");
  html = html.replace(RE_CODE, "<code>$1</code>");
  html = html.replace(RE_LINK, '<a href="$2">$1</a>');
  return html.length;
}
`;
  const lines = [];
  for (let i = 0; i < 400; i++) {
    lines.push("## Section " + i + " — Overview");
    lines.push("This has **bold_" + i + "** and *italic_" + i + "* and `code_" + i + "` plus [link](https://expo.dev/" + i + ").");
    lines.push("- item " + i + " value=" + (i * 7));
  }
  const md = lines.join("\n");
  let html = md.replace(/^##\s+(.+)$/gm, "<h2>$1</h2>");
  html = html.replace(/\*\*([^*]+)\*\*/g, "<strong>$1</strong>");
  html = html.replace(/\*([^*]+)\*/g, "<em>$1</em>");
  html = html.replace(/`([^`]+)`/g, "<code>$1</code>");
  html = html.replace(/\[([^\]]+)\]\(([^)]+)\)/g, '<a href="$2">$1</a>');
  return { src, expected: String(html.length) };
}

function j7TypedArrayBody() {
  const src = `"use strict";
function benchMain() {
  const buf = new Uint8Array(16 * 1024 * 1024);
  buf.fill(3);
  buf[12345] = 7;
  let sum = 0;
  for (let i = 0; i < buf.length; i++) sum += buf[i];
  return sum;
}
`;
  return { src, expected: String(16 * 1024 * 1024 * 3 + 4) };
}

function microBody(prelude, step, n = 1_000_000) {
  return `"use strict";
const _hold = [];
function opaque(x) { _hold.push(x); return _hold[_hold.length - 1]; }
${prelude}
function benchMain() {
  let s = 0;
  for (let i = 0; i < ${n}; i++) { ${step}; }
  return s;
}
`;
}

export function allWorkloads() {
  const N = 1_000_000;
  const HALF = N / 2;
  return [
    { id: 'boot-empty', kind: 'boot', src: '"use strict";\nfunction benchMain() { return 42; }\n', expected: '42' },
    { id: 'boot-512str', kind: 'boot', ...bootBody(512) },
    { id: 'boot-1400str', kind: 'boot', ...bootBody(1400) },
    { id: 'j1-1shape', kind: 'exec', ...j1Body(1) },
    { id: 'j1-2shape', kind: 'exec', ...j1Body(2) },
    { id: 'j1-4shape', kind: 'exec', ...j1Body(4) },
    { id: 'j3-json-1m', kind: 'exec', ...j3JsonBody(1) },
    { id: 'j4-schema', kind: 'exec', ...j4SchemaBody() },
    { id: 'j5-gen', kind: 'exec', ...j5GenBody() },
    { id: 'j6-marked', kind: 'exec', ...j6MarkedBody() },
    { id: 'j7-u8-16m', kind: 'exec', ...j7TypedArrayBody() },
    { id: 'm-loop', kind: 'micro', src: microBody('', 's += i & 1'), expected: String(HALF) },
    { id: 'm-call0', kind: 'micro', src: microBody('const f = opaque(function () { return 1; });', 's += f()'), expected: String(N) },
    { id: 'm-call1', kind: 'micro', src: microBody('const f = opaque(function (a) { return a; });', 's += f(i & 1)'), expected: String(HALF) },
    { id: 'm-call3', kind: 'micro', src: microBody('const f = opaque(function (a, b, c) { return c; });', 's += f(0, 0, i & 1)'), expected: String(HALF) },
    { id: 'm-call-method', kind: 'micro', src: microBody('class C { m() { return 1; } } const o = opaque(new C());', 's += o.m()'), expected: String(N) },
    { id: 'm-alloc-obj0', kind: 'micro', src: microBody('let last = null;', 'const o = {}; if (o !== last) s++; last = o'), expected: String(N) },
    { id: 'm-alloc-obj4', kind: 'micro', src: microBody('let last = null;', 'const o = { a: i & 1, b: 1, c: 2, d: 3 }; if (o !== last) s += o.a + o.d - 3; last = o'), expected: String(HALF) },
    { id: 'm-alloc-arr4', kind: 'micro', src: microBody('let last = null;', 'const a = [i & 1, 1, 2, 3]; if (a !== last) s += a[0] + a[3] - 3; last = a'), expected: String(HALF) },
    { id: 'm-alloc-closure', kind: 'micro', src: microBody('let last = null;', 'const c = () => i & 1; if (c !== last) s += c(); last = c'), expected: String(HALF) },
    { id: 'm-alloc-concat', kind: 'micro', src: microBody('const p = opaque(["ab", "cd", "ef", "gh"]);', 's += (p[i & 3] + p[(i + 1) & 3]).length - 3'), expected: String(N) },
  ];
}
