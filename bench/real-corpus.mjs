#!/usr/bin/env node
/**
 * Real-world JS/TS library differential correctness & profiling harness for ibex3.
 *
 * Runs 14 real-world libraries + classic OOP benchmarks across Node (oracle),
 * optional Bun, ibex3 (interpreter + --stats-detail), and optional ibex3-aot
 * (--aot-select auto), verifying exact output parity and aggregating slow-path
 * and GC hotspots.
 *
 * Usage:
 *   node bench/real-corpus.mjs [--only acorn,zod] [--samples 3] [--aot] [--bun] [--json out.json]
 */

import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { homedir } from 'node:os';
import { join, resolve } from 'node:path';

const ROOT = resolve(import.meta.dirname, '..');
const IBEX3 = process.env.IBEX3_BIN || join(ROOT, 'target/release/ibex3');
const IBEX3C = process.env.IBEX3C_BIN || join(ROOT, 'target/release/ibex3c');
const CORPUS_DIR = process.env.IBEX_CORPUS_DIR || join(homedir(), '.cache/ibex3-real-corpus');

const PACKAGES = [
  'acorn',
  'marked',
  'js-yaml',
  'zod',
  'fflate',
  'preact',
  'preact-render-to-string',
  'immer',
  'semver',
  'diff',
  'mustache',
  '@noble/hashes',
  'qs',
];

function parseArgs(argv) {
  const opts = { only: null, samples: 3, aot: false, bun: false, json: null, detail: true };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--only') opts.only = new Set(argv[++i].split(','));
    else if (a === '--samples') opts.samples = Number(argv[++i]) || 3;
    else if (a === '--aot') opts.aot = true;
    else if (a === '--bun') opts.bun = true;
    else if (a === '--json') opts.json = argv[++i];
    else if (a === '--no-detail') opts.detail = false;
  }
  return opts;
}

function ensureCorpusPackages() {
  mkdirSync(CORPUS_DIR, { recursive: true });
  const missing = PACKAGES.filter((p) => !existsSync(join(CORPUS_DIR, 'node_modules', p)));
  if (missing.length > 0) {
    console.error(`Installing real-world corpus packages in ${CORPUS_DIR}...`);
    if (!existsSync(join(CORPUS_DIR, 'package.json'))) {
      writeFileSync(join(CORPUS_DIR, 'package.json'), '{"name":"ibex3-real-corpus","private":true,"type":"module"}\n');
    }
    execFileSync('npm', ['install', '--no-audit', '--no-fund', ...PACKAGES], {
      cwd: CORPUS_DIR,
      stdio: 'inherit',
    });
  } else {
    const pkgPath = join(CORPUS_DIR, 'package.json');
    const pkg = JSON.parse(readFileSync(pkgPath, 'utf8'));
    if (pkg.type !== 'module') {
      pkg.type = 'module';
      writeFileSync(pkgPath, JSON.stringify(pkg, null, 2) + '\n');
    }
  }
}

function harnessWrap(setupCode, runBody) {
  return `${setupCode}
const _now = typeof performance !== "undefined" && typeof performance.now === "function"
  ? () => performance.now()
  : () => Date.now();
const _t0 = _now();
const _ans = (function benchRun() {
${runBody}
})();
const _ms = _now() - _t0;
console.log("OK " + String(_ans) + " TIME_MS=" + _ms.toFixed(3));
`;
}

const WORKLOADS = [
  {
    name: 'acorn',
    src: harnessWrap(
      `import * as acorn from "acorn";
const chunks = [];
for (let i = 0; i < 160; i++) {
  chunks.push(\`
export class Widget_\${i} {
  constructor(id, name, tags) {
    this.id = id;
    this.name = name;
    this.tags = tags || [];
    this.score = (id * 31 + \${i}) % 997;
  }
  compute(items, scale = 1.5) {
    let total = 0;
    for (let j = 0; j < items.length; j++) {
      const it = items[j];
      if (it && it.active) {
        total += (it.value * scale) + (this.score & 15);
      } else {
        total -= 1;
      }
    }
    return { id: this.id, total, label: \\\`w:\${i}:\\\${this.name}\\\` };
  }
}
\`);
}
const SOURCE = chunks.join("\\n");
function walk(node, stats) {
  if (!node || typeof node !== "object") return;
  if (typeof node.type === "string") {
    stats.nodes++;
    if (node.type === "Identifier") stats.ids++;
    else if (node.type === "BinaryExpression") stats.bin++;
  }
  const keys = Object.keys(node);
  for (let i = 0; i < keys.length; i++) {
    const v = node[keys[i]];
    if (Array.isArray(v)) {
      for (let j = 0; j < v.length; j++) walk(v[j], stats);
    } else if (v && typeof v === "object" && typeof v.type === "string") {
      walk(v, stats);
    }
  }
}`,
      `  const ast = acorn.parse(SOURCE, { ecmaVersion: 2022, sourceType: "module" });
  const stats = { nodes: 0, ids: 0, bin: 0 };
  walk(ast, stats);
  return stats.nodes + ":" + stats.ids + ":" + stats.bin;`
    ),
  },
  {
    name: 'marked',
    src: harnessWrap(
      `import { marked } from "marked";
const parts = [];
for (let i = 0; i < 120; i++) {
  parts.push("## Section " + i + " — Release Notes");
  parts.push("");
  parts.push("Here is **bold " + i + "**, *italic " + i + "*, \`inline_code_" + i + "\`, and a [link](https://expo.dev/docs/" + i + ").");
  parts.push("");
  parts.push("> Blockquote entry #" + i + " with ~~strike~~ and **nested *emphasis***.");
  parts.push("");
  parts.push("- First bullet " + i);
  parts.push("- Second bullet " + (i * 3));
  parts.push("- Third bullet with \`code()\`");
  parts.push("");
  parts.push("\`\`\`js\\nfunction f" + i + "(x) { return x * " + (i + 1) + "; }\\n\`\`\`");
  parts.push("");
}
const DOC = parts.join("\\n");`,
      `  let total = 0;
  for (let r = 0; r < 3; r++) {
    const html = marked.parse(DOC);
    total += html.length;
  }
  return total;`
    ),
  },
  {
    name: 'js-yaml',
    src: harnessWrap(
      `import * as yaml from "js-yaml";
const lines = ["services:"];
for (let i = 0; i < 200; i++) {
  lines.push("  svc_" + i + ":");
  lines.push("    image: registry.expo.dev/exact/service-" + (i % 17) + ":v" + (i % 5) + "." + (i % 9));
  lines.push("    replicas: " + ((i % 7) + 1));
  lines.push("    enabled: " + ((i & 1) === 0 ? "true" : "false"));
  lines.push("    ports: [" + (8000 + i) + ", " + (9000 + i) + "]");
  lines.push("    env:");
  lines.push("      NODE_ENV: production");
  lines.push("      REGION: us-west-" + ((i % 3) + 1));
  lines.push("      LIMIT: " + (i * 128 + 64));
}
const DOC = lines.join("\\n");`,
      `  let total = 0;
  for (let r = 0; r < 4; r++) {
    const obj = yaml.load(DOC);
    const dumped = yaml.dump(obj);
    total += dumped.length + Object.keys(obj.services).length;
  }
  return total;`
    ),
  },
  {
    name: 'zod',
    src: harnessWrap(
      `import { z } from "zod";
const ItemSchema = z.object({
  sku: z.string().min(3).max(24),
  qty: z.number().int().min(1).max(999),
  price: z.number().nonnegative(),
  tags: z.array(z.string()).max(6),
});
const OrderSchema = z.object({
  id: z.string().min(4),
  kind: z.enum(["buy", "sell", "transfer"]),
  priority: z.number().int().min(0).max(5),
  customer: z.object({
    name: z.string().min(2),
    active: z.boolean(),
    tier: z.union([z.literal("free"), z.literal("pro"), z.literal("enterprise")]),
  }),
  items: z.array(ItemSchema).min(1),
  note: z.string().optional(),
});
const DATA = [];
const kinds = ["buy", "sell", "transfer"];
const tiers = ["free", "pro", "enterprise"];
for (let i = 0; i < 600; i++) {
  DATA.push({
    id: "ord_" + (10000 + i),
    kind: kinds[i % 3],
    priority: i % 6,
    customer: { name: "User " + i, active: (i & 1) === 0, tier: tiers[i % 3] },
    items: [
      { sku: "SKU-" + i, qty: (i % 5) + 1, price: (i % 97) * 1.25, tags: ["a", "b"] },
      { sku: "SKU-B-" + i, qty: (i % 3) + 1, price: (i % 41) * 2.5, tags: ["c"] },
    ],
    note: (i % 4 === 0) ? "rush" : undefined,
  });
}`,
      `  let ok = 0;
  let qtySum = 0;
  for (let i = 0; i < DATA.length; i++) {
    const r = OrderSchema.safeParse(DATA[i]);
    if (r.success) {
      ok++;
      qtySum += r.data.items[0].qty + r.data.items[1].qty;
    }
  }
  return ok + ":" + qtySum;`
    ),
  },
  {
    name: 'fflate',
    src: harnessWrap(
      `import { zlibSync, unzlibSync } from "fflate";
const N = 196608;
const INPUT = new Uint8Array(N);
const pattern = "exact3-ibex3-compression-benchmark-record-payload-0123456789-abcdef\\n";
for (let i = 0; i < N; i++) {
  INPUT[i] = (pattern.charCodeAt(i % pattern.length) + ((i >> 8) & 7)) & 0xff;
}`,
      `  const comp = zlibSync(INPUT, { level: 6 });
  const back = unzlibSync(comp);
  let sum = 0;
  for (let i = 0; i < back.length; i += 17) sum = (sum + back[i]) | 0;
  return comp.length + ":" + back.length + ":" + sum;`
    ),
  },
  {
    name: 'preact-ssr',
    src: harnessWrap(
      `import { h } from "preact";
import renderToString from "preact-render-to-string";
const ROWS = [];
for (let i = 0; i < 400; i++) {
  ROWS.push({
    id: i + 1,
    name: "Deployment <" + i + "> & Region " + (i % 5),
    status: i % 3 === 0 ? "healthy" : i % 3 === 1 ? "degraded" : "deploying",
    cpu: ((i * 19) % 100),
    mem: 128 + ((i * 37) % 1024),
    tags: ["prod", "v" + (i % 4), i % 2 === 0 ? "arm64" : "x64"],
  });
}
function Badge({ text }) {
  return h("span", { class: "badge badge-" + text }, text);
}
function Row({ row }) {
  return h("tr", { key: row.id, "data-id": row.id },
    h("td", null, "#" + row.id),
    h("td", { class: "name" }, row.name),
    h("td", null, h(Badge, { text: row.status })),
    h("td", null, row.cpu + "%"),
    h("td", null, row.mem + " MiB"),
    h("td", null, row.tags.map((t) => h("code", { key: t }, t)))
  );
}
function Dashboard({ rows }) {
  return h("div", { class: "app" },
    h("header", null, h("h1", null, "Fleet Status (" + rows.length + ")")),
    h("table", null,
      h("thead", null, h("tr", null, h("th", null, "ID"), h("th", null, "Name"), h("th", null, "Status"), h("th", null, "CPU"), h("th", null, "Mem"), h("th", null, "Tags"))),
      h("tbody", null, rows.map((r) => h(Row, { key: r.id, row: r })))
    )
  );
}`,
      `  let len = 0;
  for (let r = 0; r < 5; r++) {
    const html = renderToString(h(Dashboard, { rows: ROWS }));
    len += html.length;
  }
  return len;`
    ),
  },
  {
    name: 'immer',
    src: harnessWrap(
      `import { produce } from "immer";
const INITIAL = {
  counter: 0,
  filter: "all",
  items: [],
  byId: {},
};
for (let i = 0; i < 250; i++) {
  const item = { id: i, title: "Task #" + i, done: (i & 1) === 0, score: i % 10, meta: { rev: 1, tag: "t" + (i % 4) } };
  INITIAL.items.push(item);
  INITIAL.byId["k" + i] = item;
}`,
      `  let state = INITIAL;
  for (let step = 0; step < 150; step++) {
    state = produce(state, (draft) => {
      draft.counter += 1;
      const idx = (step * 7) % draft.items.length;
      draft.items[idx].done = !draft.items[idx].done;
      draft.items[idx].score += 3;
      draft.items[idx].meta.rev += 1;
      const k = "k" + ((step * 13) % 250);
      draft.byId[k].score += 1;
    });
  }
  let sum = state.counter;
  for (let i = 0; i < state.items.length; i++) sum += state.items[i].score + (state.items[i].done ? 1 : 0);
  return sum;`
    ),
  },
  {
    name: 'semver',
    src: harnessWrap(
      `import semver from "semver";
const VERSIONS = [];
for (let maj = 0; maj < 6; maj++) {
  for (let min = 0; min < 12; min++) {
    for (let pat = 0; pat < 5; pat++) {
      VERSIONS.push(maj + "." + min + "." + pat + (pat === 4 ? "-rc." + (min % 3) : ""));
    }
  }
}
const RANGES = ["^1.2.0", ">=2.0.0 <4.5.0", "~3.4.0 || ^5.1.0", ">=0.5.0 <=2.3.4", "1.x || 4.x"];`,
      `  let hits = 0;
  for (let r = 0; r < 2; r++) {
    const sorted = semver.sort(VERSIONS.slice());
    hits += sorted[0].length + sorted[sorted.length - 1].length;
    for (let i = 0; i < RANGES.length; i++) {
      const range = RANGES[i];
      const best = semver.maxSatisfying(VERSIONS, range);
      if (best) hits += best.length;
      for (let j = 0; j < VERSIONS.length; j++) {
        if (semver.satisfies(VERSIONS[j], range)) hits++;
      }
    }
  }
  return hits;`
    ),
  },
  {
    name: 'diff',
    src: harnessWrap(
      `import { diffLines, diffWords } from "diff";
const A_LINES = [];
const B_LINES = [];
for (let i = 0; i < 300; i++) {
  A_LINES.push("line " + i + ": alpha beta gamma delta value=" + (i * 3));
  if (i % 15 === 0) {
    B_LINES.push("line " + i + ": alpha BETA_CHANGED gamma delta value=" + (i * 3 + 1));
  } else if (i % 23 === 0) {
    B_LINES.push("inserted line near " + i);
    B_LINES.push("line " + i + ": alpha beta gamma delta value=" + (i * 3));
  } else if (i % 29 !== 0) {
    B_LINES.push("line " + i + ": alpha beta gamma delta value=" + (i * 3));
  }
}
const A = A_LINES.join("\\n");
const B = B_LINES.join("\\n");
const WA = A_LINES.slice(0, 80).join(" ");
const WB = B_LINES.slice(0, 80).join(" ");`,
      `  let total = 0;
  for (let r = 0; r < 5; r++) {
    const dl = diffLines(A, B);
    const dw = diffWords(WA, WB);
    total += dl.length * 1000 + dw.length;
  }
  return total;`
    ),
  },
  {
    name: 'mustache',
    src: harnessWrap(
      `import Mustache from "mustache";
const TEMPLATE = \`<div class="catalog">
  <h1>{{title}}</h1>
  <ul>
  {{#items}}
    <li class="{{#featured}}featured{{/featured}}{{^featured}}normal{{/featured}}">
      <strong>{{name}}</strong> — USD {{price}}
      <p>{{desc}}</p>
      <span>{{#tags}}[{{.}}] {{/tags}}</span>
    </li>
  {{/items}}
  </ul>
</div>\`;
const VIEW = { title: "Exact3 & Ibex3 Store <2026>", items: [] };
for (let i = 0; i < 400; i++) {
  VIEW.items.push({
    name: "Product <" + i + "> & Co",
    price: ((i * 17) % 500) + 9,
    featured: (i % 5) === 0,
    desc: "Fast, compact item #" + i + " with \\"quotes\\" & <tags>.",
    tags: ["fast", "small", "tier-" + (i % 4)],
  });
}`,
      `  let len = 0;
  for (let r = 0; r < 4; r++) {
    len += Mustache.render(TEMPLATE, VIEW).length;
  }
  return len;`
    ),
  },
  {
    name: 'noble-sha256',
    src: harnessWrap(
      `import { sha256 } from "@noble/hashes/sha2.js";
import { hmac } from "@noble/hashes/hmac.js";
const DATA = new Uint8Array(131072);
for (let i = 0; i < DATA.length; i++) DATA[i] = (i * 31 + 7) & 0xff;
const KEY = new Uint8Array(32);
for (let i = 0; i < 32; i++) KEY[i] = (i * 13 + 3) & 0xff;`,
      `  let d = sha256(DATA);
  for (let i = 0; i < 150; i++) {
    d = hmac(sha256, KEY, d);
  }
  let acc = 0;
  for (let i = 0; i < d.length; i++) acc = (acc * 33 + d[i]) | 0;
  return acc;`
    ),
  },
  {
    name: 'qs',
    src: harnessWrap(
      `import qs from "qs";
const QUERIES = [];
for (let i = 0; i < 500; i++) {
  QUERIES.push(
    "filter[status]=active&filter[region]=us-west-" + (i % 4) +
    "&sort[0][field]=created_at&sort[0][dir]=desc&page[size]=25&page[num]=" + i +
    "&tags[0]=alpha&tags[1]=beta%20" + i + "&meta[user][id]=" + (1000 + i)
  );
}`,
      `  let total = 0;
  for (let i = 0; i < QUERIES.length; i++) {
    const parsed = qs.parse(QUERIES[i]);
    const back = qs.stringify(parsed);
    total += back.length;
  }
  return total;`
    ),
  },
  {
    name: 'richards',
    src: harnessWrap(
      `// Classic Octane Richards OS task-scheduler benchmark (OOP dispatch + linked lists)
const COUNT = 1000;
const EXPECTED_QUEUE_COUNT = 2322;
const EXPECTED_HOLD_COUNT = 928;
const ID_IDLE = 0, ID_WORKER = 1, ID_HANDLER_A = 2, ID_HANDLER_B = 3, ID_DEVICE_A = 4, ID_DEVICE_B = 5;
const NUMBER_OF_IDS = 6;
const KIND_DEVICE = 0, KIND_WORK = 1;
const STATE_RUNNING = 0, STATE_RUNNABLE = 1, STATE_SUSPENDED = 2, STATE_HELD = 4;
const STATE_SUSPENDED_RUNNABLE = STATE_SUSPENDED | STATE_RUNNABLE;
const STATE_NOT_HELD = ~STATE_HELD;
const DATA_SIZE = 4;

class Packet {
  constructor(link, id, kind) {
    this.link = link; this.id = id; this.kind = kind;
    this.a1 = 0; this.a2 = new Array(DATA_SIZE);
  }
  addTo(queue) {
    this.link = null;
    if (queue == null) return this;
    let peek, next = queue;
    while ((peek = next.link) != null) next = peek;
    next.link = this;
    return queue;
  }
}
class TaskControlBlock {
  constructor(link, id, priority, queue, task) {
    this.link = link; this.id = id; this.priority = priority;
    this.queue = queue; this.task = task;
    this.state = queue == null ? STATE_SUSPENDED : STATE_SUSPENDED_RUNNABLE;
  }
  setRunning() { this.state = STATE_RUNNING; }
  markAsNotHeld() { this.state = this.state & STATE_NOT_HELD; }
  markAsHeld() { this.state = this.state | STATE_HELD; }
  isHeldOrSuspended() { return (this.state & STATE_HELD) !== 0 || (this.state === STATE_SUSPENDED); }
  markAsSuspended() { this.state = this.state | STATE_SUSPENDED; }
  markAsRunnable() { this.state = this.state | STATE_RUNNABLE; }
  run() {
    let packet = null;
    if (this.state === STATE_SUSPENDED_RUNNABLE) {
      packet = this.queue; this.queue = packet.link;
      this.state = this.queue == null ? STATE_RUNNING : STATE_RUNNABLE;
    }
    return this.task.run(packet);
  }
  checkPriorityAdd(task, packet) {
    if (this.queue == null) {
      this.queue = packet; this.markAsRunnable();
      if (this.priority > task.priority) return this;
    } else { this.queue = packet.addTo(this.queue); }
    return task;
  }
}
class IdleTask {
  constructor(scheduler, v1, count) { this.scheduler = scheduler; this.v1 = v1; this.count = count; }
  run() {
    this.count--;
    if (this.count === 0) return this.scheduler.holdCurrent();
    if ((this.v1 & 1) === 0) { this.v1 = this.v1 >> 1; return this.scheduler.release(ID_DEVICE_A); }
    this.v1 = (this.v1 >> 1) ^ 0xD008;
    return this.scheduler.release(ID_DEVICE_B);
  }
}
class DeviceTask {
  constructor(scheduler) { this.scheduler = scheduler; this.v1 = null; }
  run(packet) {
    if (packet == null) {
      if (this.v1 == null) return this.scheduler.suspendCurrent();
      const v = this.v1; this.v1 = null; return this.scheduler.queue(v);
    }
    this.v1 = packet; return this.scheduler.holdCurrent();
  }
}
class WorkerTask {
  constructor(scheduler, v1, v2) { this.scheduler = scheduler; this.v1 = v1; this.v2 = v2; }
  run(packet) {
    if (packet == null) return this.scheduler.suspendCurrent();
    this.v1 = (this.v1 === ID_HANDLER_A) ? ID_HANDLER_B : ID_HANDLER_A;
    packet.id = this.v1; packet.a1 = 0;
    for (let i = 0; i < DATA_SIZE; i++) {
      this.v2++; if (this.v2 > 26) this.v2 = 1;
      packet.a2[i] = this.v2;
    }
    return this.scheduler.queue(packet);
  }
}
class HandlerTask {
  constructor(scheduler) { this.scheduler = scheduler; this.v1 = null; this.v2 = null; }
  run(packet) {
    if (packet != null) {
      if (packet.kind === KIND_WORK) this.v1 = packet.addTo(this.v1);
      else this.v2 = packet.addTo(this.v2);
    }
    if (this.v1 != null) {
      const count = this.v1.a1;
      if (count < DATA_SIZE) {
        if (this.v2 != null) {
          const v = this.v2; this.v2 = this.v2.link;
          v.a1 = this.v1.a2[count]; this.v1.a1 = count + 1;
          return this.scheduler.queue(v);
        }
      } else {
        const v = this.v1; this.v1 = this.v1.link;
        return this.scheduler.queue(v);
      }
    }
    return this.scheduler.suspendCurrent();
  }
}
class Scheduler {
  constructor() {
    this.queueCount = 0; this.holdCount = 0;
    this.blocks = new Array(NUMBER_OF_IDS);
    this.list = null; this.currentTcb = null; this.currentId = null;
  }
  addTask(id, priority, queue, task) {
    this.currentTcb = new TaskControlBlock(this.list, id, priority, queue, task);
    this.list = this.currentTcb; this.blocks[id] = this.currentTcb;
  }
  addIdleTask(id, priority, queue, count) {
    this.addTask(id, priority, queue, new IdleTask(this, 1, count));
    this.currentTcb.setRunning();
  }
  schedule() {
    this.currentTcb = this.list;
    while (this.currentTcb != null) {
      if (this.currentTcb.isHeldOrSuspended()) this.currentTcb = this.currentTcb.link;
      else { this.currentId = this.currentTcb.id; this.currentTcb = this.currentTcb.run(); }
    }
  }
  release(id) {
    const tcb = this.blocks[id]; if (tcb == null) return tcb;
    tcb.markAsNotHeld();
    return tcb.priority > this.currentTcb.priority ? tcb : this.currentTcb;
  }
  holdCurrent() { this.holdCount++; this.currentTcb.markAsHeld(); return this.currentTcb.link; }
  suspendCurrent() { this.currentTcb.markAsSuspended(); return this.currentTcb; }
  queue(packet) {
    const t = this.blocks[packet.id]; if (t == null) return t;
    this.queueCount++; packet.link = null; packet.id = this.currentId;
    return t.checkPriorityAdd(this.currentTcb, packet);
  }
}
function runRichardsOnce() {
  const s = new Scheduler();
  s.addIdleTask(ID_IDLE, 0, null, COUNT);
  let q = new Packet(null, ID_WORKER, KIND_WORK);
  q = new Packet(q, ID_WORKER, KIND_WORK);
  s.addTask(ID_WORKER, 1000, q, new WorkerTask(s, ID_HANDLER_A, 0));
  q = new Packet(null, ID_DEVICE_A, KIND_DEVICE);
  q = new Packet(q, ID_DEVICE_A, KIND_DEVICE);
  q = new Packet(q, ID_DEVICE_A, KIND_DEVICE);
  s.addTask(ID_HANDLER_A, 2000, q, new HandlerTask(s));
  q = new Packet(null, ID_DEVICE_B, KIND_DEVICE);
  q = new Packet(q, ID_DEVICE_B, KIND_DEVICE);
  q = new Packet(q, ID_DEVICE_B, KIND_DEVICE);
  s.addTask(ID_HANDLER_B, 3000, q, new HandlerTask(s));
  s.addTask(ID_DEVICE_A, 4000, null, new DeviceTask(s));
  s.addTask(ID_DEVICE_B, 5000, null, new DeviceTask(s));
  s.schedule();
  if (s.queueCount !== EXPECTED_QUEUE_COUNT || s.holdCount !== EXPECTED_HOLD_COUNT) {
    throw new Error("bad richards result: " + s.queueCount + "/" + s.holdCount);
  }
  return s.queueCount + s.holdCount;
}`,
      `  let acc = 0;
  for (let i = 0; i < 60; i++) acc += runRichardsOnce();
  return acc;`
    ),
  },
  {
    name: 'deltablue',
    src: harnessWrap(
      `// Classic Octane DeltaBlue constraint solver (inheritance, polymorphic dispatch, new)
class OrderedCollection {
  constructor() { this.elms = []; }
  add(elm) { this.elms.push(elm); }
  at(i) { return this.elms[i]; }
  size() { return this.elms.length; }
  removeFirst() { return this.elms.pop(); }
  remove(elm) {
    let idx = 0, skipped = 0;
    for (let i = 0; i < this.elms.length; i++) {
      const v = this.elms[i];
      if (v !== elm) { this.elms[idx++] = v; } else { skipped++; }
    }
    for (let i = 0; i < skipped; i++) this.elms.pop();
  }
}
class Strength {
  constructor(v, name) { this.strengthValue = v; this.name = name; }
  static stronger(s1, s2) { return s1.strengthValue < s2.strengthValue; }
  static weaker(s1, s2) { return s1.strengthValue > s2.strengthValue; }
  static weakestOf(s1, s2) { return Strength.weaker(s1, s2) ? s1 : s2; }
  nextWeaker() {
    switch (this.strengthValue) {
      case 0: return Strength.WEAKEST;
      case 1: return Strength.WEAK_DEFAULT;
      case 2: return Strength.NORMAL;
      case 3: return Strength.STRONG_DEFAULT;
      case 4: return Strength.PREFERRED;
      case 5: return Strength.REQUIRED;
    }
  }
}
Strength.REQUIRED = new Strength(0, "required");
Strength.STRONG_PREFERRED = new Strength(1, "strongPreferred");
Strength.PREFERRED = new Strength(2, "preferred");
Strength.STRONG_DEFAULT = new Strength(3, "strongDefault");
Strength.NORMAL = new Strength(4, "normal");
Strength.WEAK_DEFAULT = new Strength(5, "weakDefault");
Strength.WEAKEST = new Strength(6, "weakest");

const NONE = 0, BACKWARD = 1, FORWARD = 2;

class Constraint {
  constructor(strength) { this.strength = strength; }
  addConstraint() { this.addToGraph(); planner.incrementalAdd(this); }
  satisfy(mark) {
    this.chooseMethod(mark);
    if (!this.isSatisfied()) {
      if (this.strength === Strength.REQUIRED) throw new Error("Could not satisfy required constraint");
      return null;
    }
    this.markInputs(mark);
    const out = this.output();
    const overridden = out.determinedBy;
    if (overridden != null) overridden.markUnsatisfied();
    out.determinedBy = this;
    if (!planner.addPropagate(this, mark)) throw new Error("Cycle encountered");
    out.mark = mark;
    return overridden;
  }
  destroyConstraint() {
    if (this.isSatisfied()) planner.incrementalRemove(this);
    else this.removeFromGraph();
  }
  isInput() { return false; }
}
class UnaryConstraint extends Constraint {
  constructor(v, strength) {
    super(strength);
    this.myOutput = v; this.satisfied = false; this.addConstraint();
  }
  addToGraph() { this.myOutput.addConstraint(this); this.satisfied = false; }
  chooseMethod(mark) { this.satisfied = (this.myOutput.mark !== mark) && Strength.stronger(this.strength, this.myOutput.walkStrength); }
  isSatisfied() { return this.satisfied; }
  markInputs() {}
  output() { return this.myOutput; }
  recalculate() { this.myOutput.walkStrength = this.strength; this.myOutput.stay = !this.isInput(); if (this.myOutput.stay) this.execute(); }
  markUnsatisfied() { this.satisfied = false; }
  inputsKnown() { return true; }
  removeFromGraph() { if (this.myOutput != null) this.myOutput.removeConstraint(this); this.satisfied = false; }
}
class StayConstraint extends UnaryConstraint {
  execute() {}
}
class EditConstraint extends UnaryConstraint {
  isInput() { return true; }
  execute() {}
}
class BinaryConstraint extends Constraint {
  constructor(var1, var2, strength, deferAdd = false) {
    super(strength);
    this.v1 = var1; this.v2 = var2; this.direction = NONE;
    if (!deferAdd) this.addConstraint();
  }
  chooseMethod(mark) {
    if (this.v1.mark === mark) {
      this.direction = (this.v2.mark !== mark && Strength.stronger(this.strength, this.v2.walkStrength)) ? FORWARD : NONE;
    }
    if (this.v2.mark === mark) {
      this.direction = (this.v1.mark !== mark && Strength.stronger(this.strength, this.v1.walkStrength)) ? BACKWARD : NONE;
    }
    if (Strength.weaker(this.v1.walkStrength, this.v2.walkStrength)) {
      this.direction = Strength.stronger(this.strength, this.v1.walkStrength) ? BACKWARD : NONE;
    } else {
      this.direction = Strength.stronger(this.strength, this.v2.walkStrength) ? FORWARD : BACKWARD;
    }
  }
  addToGraph() { this.v1.addConstraint(this); this.v2.addConstraint(this); this.direction = NONE; }
  isSatisfied() { return this.direction !== NONE; }
  markInputs(mark) { this.input().mark = mark; }
  input() { return (this.direction === FORWARD) ? this.v1 : this.v2; }
  output() { return (this.direction === FORWARD) ? this.v2 : this.v1; }
  recalculate() {
    const ihn = this.input(), out = this.output();
    out.walkStrength = Strength.weakestOf(this.strength, ihn.walkStrength);
    out.stay = ihn.stay;
    if (out.stay) this.execute();
  }
  markUnsatisfied() { this.direction = NONE; }
  inputsKnown(mark) { const i = this.input(); return i.mark === mark || i.stay || i.determinedBy == null; }
  removeFromGraph() { if (this.v1 != null) this.v1.removeConstraint(this); if (this.v2 != null) this.v2.removeConstraint(this); this.direction = NONE; }
}
class ScaleConstraint extends BinaryConstraint {
  constructor(src, scale, offset, dest, strength) {
    super(src, dest, strength, true);
    this.scale = scale; this.offset = offset;
    this.addConstraint();
  }
  addToGraph() { super.addToGraph(); if (this.scale) { this.scale.addConstraint(this); this.offset.addConstraint(this); } }
  removeFromGraph() { super.removeFromGraph(); if (this.scale != null) this.scale.removeConstraint(this); if (this.offset != null) this.offset.removeConstraint(this); }
  markInputs(mark) { super.markInputs(mark); if (this.scale) { this.scale.mark = this.offset.mark = mark; } }
  execute() {
    if (!this.scale) return;
    if (this.direction === FORWARD) this.v2.value = this.v1.value * this.scale.value + this.offset.value;
    else this.v1.value = Math.trunc((this.v2.value - this.offset.value) / this.scale.value);
  }
  recalculate() {
    if (!this.scale) return;
    const ihn = this.input(), out = this.output();
    out.walkStrength = Strength.weakestOf(this.strength, ihn.walkStrength);
    out.stay = ihn.stay && this.scale.stay && this.offset.stay;
    if (out.stay) this.execute();
  }
}
class EqualityConstraint extends BinaryConstraint {
  execute() { this.output().value = this.input().value; }
}
class Variable {
  constructor(name, initialValue) {
    this.value = initialValue || 0; this.constraints = new OrderedCollection();
    this.determinedBy = null; this.mark = 0; this.walkStrength = Strength.WEAKEST;
    this.stay = true; this.name = name;
  }
  addConstraint(c) { this.constraints.add(c); }
  removeConstraint(c) { this.constraints.remove(c); if (this.determinedBy === c) this.determinedBy = null; }
}
class Plan {
  constructor() { this.v = new OrderedCollection(); }
  addConstraint(c) { this.v.add(c); }
  execute() { for (let i = 0; i < this.v.size(); i++) this.v.at(i).execute(); }
}
class Planner {
  constructor() { this.currentMark = 0; }
  incrementalAdd(c) {
    const mark = this.newMark();
    let overridden = c.satisfy(mark);
    while (overridden != null) overridden = overridden.satisfy(mark);
  }
  incrementalRemove(c) {
    const out = c.output(); c.markUnsatisfied(); c.removeFromGraph();
    const unsatisfied = this.removePropagateFrom(out);
    let strength = Strength.REQUIRED;
    do {
      for (let i = 0; i < unsatisfied.size(); i++) {
        const u = unsatisfied.at(i);
        if (u.strength === strength) this.incrementalAdd(u);
      }
      strength = strength.nextWeaker();
    } while (strength !== Strength.WEAKEST);
  }
  newMark() { return ++this.currentMark; }
  makePlan(sources) {
    const mark = this.newMark(); const plan = new Plan(); const todo = sources;
    while (todo.size() > 0) {
      const c = todo.removeFirst();
      if (c.output().mark !== mark && c.inputsKnown(mark)) {
        plan.addConstraint(c); c.output().mark = mark;
        this.addConstraintsConsumingTo(c.output(), todo);
      }
    }
    return plan;
  }
  extractPlanFromConstraints(constraints) {
    const sources = new OrderedCollection();
    for (let i = 0; i < constraints.size(); i++) {
      const c = constraints.at(i);
      if (c.isInput() && c.isSatisfied()) sources.add(c);
    }
    return this.makePlan(sources);
  }
  addPropagate(c, mark) {
    const todo = new OrderedCollection(); todo.add(c);
    while (todo.size() > 0) {
      const d = todo.removeFirst();
      if (d.output().mark === mark) { this.incrementalRemove(c); return false; }
      d.recalculate(); this.addConstraintsConsumingTo(d.output(), todo);
    }
    return true;
  }
  removePropagateFrom(out) {
    out.determinedBy = null; out.walkStrength = Strength.WEAKEST; out.stay = true;
    const unsatisfied = new OrderedCollection(); const todo = new OrderedCollection(); todo.add(out);
    while (todo.size() > 0) {
      const v = todo.removeFirst();
      for (let i = 0; i < v.constraints.size(); i++) {
        const c = v.constraints.at(i); if (!c.isSatisfied()) unsatisfied.add(c);
      }
      const determining = v.determinedBy;
      for (let i = 0; i < v.constraints.size(); i++) {
        const next = v.constraints.at(i);
        if (next !== determining && next.isSatisfied()) { next.recalculate(); todo.add(next.output()); }
      }
    }
    return unsatisfied;
  }
  addConstraintsConsumingTo(v, coll) {
    const determining = v.determinedBy; const cc = v.constraints;
    for (let i = 0; i < cc.size(); i++) {
      const c = cc.at(i); if (c !== determining && c.isSatisfied()) coll.add(c);
    }
  }
}
let planner = null;
function chainTest(n) {
  planner = new Planner();
  let prev = null, first = null, last = null;
  for (let i = 0; i <= n; i++) {
    const v = new Variable("v" + i, 0);
    if (prev != null) new EqualityConstraint(prev, v, Strength.REQUIRED);
    if (i === 0) first = v;
    if (i === n) last = v;
    prev = v;
  }
  new StayConstraint(last, Strength.STRONG_DEFAULT);
  const edit = new EditConstraint(first, Strength.PREFERRED);
  const edits = new OrderedCollection(); edits.add(edit);
  const plan = planner.extractPlanFromConstraints(edits);
  let sum = 0;
  for (let i = 0; i < 100; i++) { first.value = i; plan.execute(); sum += last.value; }
  return sum;
}
function projectionTest(n) {
  planner = new Planner();
  const scale = new Variable("scale", 10);
  const offset = new Variable("offset", 1000);
  let src = null, dst = null;
  const dests = new OrderedCollection();
  for (let i = 0; i < n; i++) {
    src = new Variable("src" + i, i);
    dst = new Variable("dst" + i, i);
    dests.add(dst);
    new StayConstraint(src, Strength.NORMAL);
    new ScaleConstraint(src, scale, offset, dst, Strength.REQUIRED);
  }
  const edit = new EditConstraint(src, Strength.PREFERRED);
  const edits = new OrderedCollection(); edits.add(edit);
  const plan = planner.extractPlanFromConstraints(edits);
  for (let i = 0; i < 10; i++) { src.value = 17 + i; plan.execute(); }
  return dst.value;
}`,
      `  let acc = 0;
  for (let r = 0; r < 12; r++) {
    acc += chainTest(100);
    acc += projectionTest(100);
  }
  return acc;`
    ),
  },
];

function median(arr) {
  const s = [...arr].sort((a, b) => a - b);
  return s[Math.floor(s.length / 2)];
}

function runProcess(cmd, args, cwd, extraEnv = {}) {
  const t0 = performance.now();
  const res = spawnSync(cmd, args, {
    cwd,
    encoding: 'utf8',
    maxBuffer: 16 * 1024 * 1024,
    timeout: 30000,
    env: { ...process.env, ...extraEnv },
  });
  const wallMs = performance.now() - t0;
  return { status: res.status, stdout: res.stdout || '', stderr: res.stderr || '', wallMs };
}

function parseOkOutput(stdout) {
  const m = stdout.match(/OK\s+(\S+)\s+TIME_MS=([0-9.]+)/);
  if (!m) return null;
  return { ans: m[1], execMs: Number(m[2]) };
}

function parseStats(stderr) {
  const stats = {};
  const m = stderr.match(/^stats:\s+(.+)$/m);
  if (m) {
    for (const part of m[1].trim().split(/\s+/)) {
      const [k, v] = part.split('=');
      if (k && v !== undefined && /^\d+$/.test(v)) stats[k] = Number(v);
    }
  }
  const detailLines = stderr.split('\n').filter((l) => l.startsWith('stats-detail:') || l.startsWith('  top_'));
  return { stats, detailLines };
}

const opts = parseArgs(process.argv.slice(2));
ensureCorpusPackages();
const workDir = join(CORPUS_DIR, 'work');
mkdirSync(workDir, { recursive: true });

const selected = opts.only ? WORKLOADS.filter((w) => opts.only.has(w.name)) : WORKLOADS;
const results = [];

console.log(`Running ${selected.length} real-world workloads (samples=${opts.samples}, aot=${opts.aot}, bun=${opts.bun})\n`);

for (const w of selected) {
  const entryPath = join(workDir, `${w.name}.mjs`);
  const bundlePath = join(workDir, `${w.name}.bundle.mjs`);
  const ibcPath = join(workDir, `${w.name}.ibc`);
  const aotBin = join(workDir, `${w.name}.aot`);
  writeFileSync(entryPath, w.src);

  // Bundle with bun so Node, Bun, and ibex3 execute the exact same standalone ESM bundle
  const bres = runProcess('bun', ['build', entryPath, '--outfile', bundlePath, '--target=browser', '--format=esm'], CORPUS_DIR);
  const runPath = bres.status === 0 && existsSync(bundlePath) ? bundlePath : entryPath;

  // 1. Node oracle
  const nodeTimes = [];
  let expected = null;
  let nodeErr = null;
  for (let s = 0; s < opts.samples; s++) {
    const r = runProcess('node', [runPath], CORPUS_DIR);
    if (r.status !== 0) {
      nodeErr = r.stderr.trim().split('\n').slice(0, 4).join(' | ');
      break;
    }
    const parsed = parseOkOutput(r.stdout);
    if (!parsed) {
      nodeErr = `no OK line: ${r.stdout.slice(0, 120)}`;
      break;
    }
    expected = parsed.ans;
    nodeTimes.push(parsed.execMs);
  }
  if (nodeErr) {
    console.log(`[SKIP] ${w.name}: node oracle failed: ${nodeErr}`);
    results.push({ name: w.name, status: 'node_fail', error: nodeErr });
    continue;
  }
  const nodeMs = median(nodeTimes);

  // 2. Optional Bun
  let bunMs = null;
  if (opts.bun) {
    const bunTimes = [];
    for (let s = 0; s < opts.samples; s++) {
      const r = runProcess('bun', [runPath], CORPUS_DIR);
      const parsed = r.status === 0 ? parseOkOutput(r.stdout) : null;
      if (parsed && parsed.ans === expected) bunTimes.push(parsed.execMs);
    }
    if (bunTimes.length) bunMs = median(bunTimes);
  }

  // 3. Compile with ibex3c
  const comp = runProcess(IBEX3C, [runPath, '-o', ibcPath], CORPUS_DIR);
  if (comp.status !== 0) {
    const err = comp.stderr.trim().split('\n').slice(0, 5).join(' | ');
    console.log(`[COMPILE FAIL] ${w.name}: ${err}`);
    results.push({ name: w.name, status: 'compile_fail', expected, nodeMs, error: err });
    continue;
  }
  const ibcBytes = statSync(ibcPath).size;

  // 4. Run on ibex3 (interpreter)
  const ibexTimes = [];
  const ibexWall = [];
  let ibexErr = null;
  let lastStats = null;
  for (let s = 0; s < opts.samples; s++) {
    const flags = s === 0 && opts.detail ? ['--stats-detail', ibcPath] : ['--stats', ibcPath];
    const r = runProcess(IBEX3, flags, CORPUS_DIR);
    if (r.status !== 0) {
      ibexErr = r.stderr.trim().split('\n').slice(0, 5).join(' | ');
      break;
    }
    const parsed = parseOkOutput(r.stdout);
    if (!parsed) {
      ibexErr = `no OK line: ${r.stdout.slice(0, 120)}`;
      break;
    }
    if (parsed.ans !== expected) {
      ibexErr = `MISMATCH: expected=${expected} got=${parsed.ans}`;
      break;
    }
    ibexTimes.push(parsed.execMs);
    ibexWall.push(r.wallMs);
    if (s === 0) lastStats = parseStats(r.stderr);
  }
  if (ibexErr) {
    console.log(`[RUNTIME FAIL] ${w.name}: ${ibexErr}`);
    results.push({ name: w.name, status: 'runtime_fail', expected, nodeMs, ibcBytes, error: ibexErr });
    continue;
  }
  const ibexMs = median(ibexTimes);

  // 5. Optional selective AOT
  let aotMs = null;
  let aotErr = null;
  if (opts.aot) {
    const compAot = runProcess(IBEX3C, [runPath, '--aot', '--aot-select', 'auto', '-o', aotBin], CORPUS_DIR);
    if (compAot.status !== 0) {
      aotErr = compAot.stderr.trim().split('\n').slice(0, 3).join(' | ');
    } else {
      const aotTimes = [];
      for (let s = 0; s < opts.samples; s++) {
        const r = runProcess(aotBin, [], CORPUS_DIR);
        const parsed = r.status === 0 ? parseOkOutput(r.stdout) : null;
        if (!parsed || parsed.ans !== expected) {
          aotErr = parsed ? `AOT MISMATCH: ${parsed.ans} != ${expected}` : r.stderr.trim().slice(0, 120);
          break;
        }
        aotTimes.push(parsed.execMs);
      }
      if (!aotErr && aotTimes.length) aotMs = median(aotTimes);
    }
  }

  const st = lastStats?.stats || {};
  const ratio = (ibexMs / Math.max(nodeMs, 0.01)).toFixed(2);
  const aotFailed = Boolean(opts.aot && aotErr);
  const status = aotFailed ? 'aot_fail' : 'pass';
  const tag = aotFailed ? '[AOT FAIL]' : '[PASS]';
  let line = `${tag} ${w.name.padEnd(13)} ibex3=${ibexMs.toFixed(1).padStart(7)}ms  node=${nodeMs.toFixed(1).padStart(6)}ms (${ratio.padStart(5)}x)`;
  if (bunMs !== null) line += `  bun=${bunMs.toFixed(1).padStart(6)}ms`;
  if (aotMs !== null) line += `  aot=${aotMs.toFixed(1).padStart(7)}ms`;
  else if (aotErr) line += `  aot=ERR (${aotErr})`;
  line += `  ibc=${(ibcBytes / 1024).toFixed(0).padStart(4)}K  gc=${st.minor_gcs || 0}/${st.major_gcs || 0} (${((st.minor_gc_total_us || 0) + (st.major_gc_total_us || 0)) / 1000 | 0}ms)`;
  line += `  slow[get=${st.slow_get || 0} put=${st.slow_put || 0} call=${st.slow_call || 0} new=${st.slow_construct || 0} add=${st.slow_add || 0} gval=${st.slow_get_val || 0} pval=${st.slow_put_val || 0}]`;
  console.log(line);
  if (opts.detail && lastStats?.detailLines?.length) {
    for (const dl of lastStats.detailLines) console.log(`       ${dl}`);
  }
  const backends = { vm: 'pass' };
  if (opts.aot) backends.aot = aotFailed ? 'fail' : 'pass';
  results.push({
    name: w.name,
    status,
    backends,
    ...(aotFailed ? { error: aotErr } : {}),
    expected,
    nodeMs,
    bunMs,
    ibexMs,
    ibexWallMs: median(ibexWall),
    aotMs,
    aotErr,
    ibcBytes,
    stats: st,
    detailLines: lastStats?.detailLines || [],
  });
}

// Summary
const passed = results.filter((r) => r.status === 'pass');
const failed = results.filter((r) => r.status !== 'pass');
console.log(`\n=== SUMMARY: ${passed.length}/${results.length} passed, ${failed.length} failed ===`);
if (failed.length) {
  for (const f of failed) console.log(`  FAIL ${f.name} (${f.status}): ${f.error || f.aotErr || 'failed'}`);
}
if (opts.json) {
  writeFileSync(opts.json, JSON.stringify({ date: new Date().toISOString(), results }, null, 2) + '\n');
  console.log(`Wrote JSON report to ${opts.json}`);
}
if (failed.length > 0) {
  process.exitCode = 1;
}
