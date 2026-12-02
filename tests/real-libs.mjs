#!/usr/bin/env node
// Real-world JS/TS library pattern smoke suite (Exact3-representative workloads):
// 1. Zod-like fluent schema validator
// 2. Reactive Signals + Proxy store with diamond computed derivations
// 3. Async Effect / Task pipeline (concurrency queue, retry, generator do-notation)
// 4. Recursive-descent JSON-query parser & evaluator (sticky /y lexer + AST private fields + visitor)
// 5. Multi-file TypeScript ES module graph (barrel re-exports, live bindings, generics, enums)

import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';

const ROOT = resolve(import.meta.dirname, '..');
const IBEX3 = process.env.IBEX3_BIN || join(ROOT, 'target/release/ibex3');
const IBEX3C = process.env.IBEX3C_BIN || join(ROOT, 'target/release/ibex3c');
const AOT_MODE = process.env.IBEX3_AOT === '1';

const SINGLE_FILE_SUITES = [
  {
    name: 'zod-like-schema-validator',
    src: `
class Schema {
  constructor(parseFn) {
    this._parse = parseFn;
  }
  safeParse(input, path = []) {
    return this._parse(input, path);
  }
  optional() {
    const inner = this;
    return new Schema((val, path) =>
      val === undefined ? { ok: true, data: undefined } : inner.safeParse(val, path)
    );
  }
  transform(fn) {
    const inner = this;
    return new Schema((val, path) => {
      const r = inner.safeParse(val, path);
      return r.ok ? { ok: true, data: fn(r.data) } : r;
    });
  }
  refine(pred, message) {
    const inner = this;
    return new Schema((val, path) => {
      const r = inner.safeParse(val, path);
      if (!r.ok) return r;
      if (!pred(r.data)) return { ok: false, issues: [{ path: path.slice(), message }] };
      return r;
    });
  }
}

const z = {
  string() {
    const checks = [];
    const s = new Schema((val, path) => {
      if (typeof val !== "string") {
        return { ok: false, issues: [{ path: path.slice(), message: "expected string" }] };
      }
      const issues = [];
      for (const chk of checks) {
        const msg = chk(val);
        if (msg) issues.push({ path: path.slice(), message: msg });
      }
      return issues.length ? { ok: false, issues } : { ok: true, data: val };
    });
    s.min = (n) => { checks.push(v => v.length < n ? "min:" + n : null); return s; };
    s.max = (n) => { checks.push(v => v.length > n ? "max:" + n : null); return s; };
    return s;
  },
  number() {
    const checks = [];
    const s = new Schema((val, path) => {
      if (typeof val !== "number" || Number.isNaN(val)) {
        return { ok: false, issues: [{ path: path.slice(), message: "expected number" }] };
      }
      const issues = [];
      for (const chk of checks) {
        const msg = chk(val);
        if (msg) issues.push({ path: path.slice(), message: msg });
      }
      return issues.length ? { ok: false, issues } : { ok: true, data: val };
    });
    s.int = () => { checks.push(v => !Number.isInteger(v) ? "int" : null); return s; };
    s.min = (n) => { checks.push(v => v < n ? "min:" + n : null); return s; };
    return s;
  },
  literal(expected) {
    return new Schema((val, path) =>
      val === expected
        ? { ok: true, data: val }
        : { ok: false, issues: [{ path: path.slice(), message: "expected:" + expected }] }
    );
  },
  array(itemSchema) {
    return new Schema((val, path) => {
      if (!Array.isArray(val)) {
        return { ok: false, issues: [{ path: path.slice(), message: "expected array" }] };
      }
      const out = [];
      const issues = [];
      for (let i = 0; i < val.length; i++) {
        const r = itemSchema.safeParse(val[i], [...path, i]);
        if (r.ok) out.push(r.data);
        else issues.push(...r.issues);
      }
      return issues.length ? { ok: false, issues } : { ok: true, data: out };
    });
  },
  object(shape) {
    const keys = Object.keys(shape);
    return new Schema((val, path) => {
      if (val === null || typeof val !== "object" || Array.isArray(val)) {
        return { ok: false, issues: [{ path: path.slice(), message: "expected object" }] };
      }
      const out = {};
      const issues = [];
      for (const k of keys) {
        const r = shape[k].safeParse(val[k], [...path, k]);
        if (r.ok) {
          if (r.data !== undefined || Object.hasOwn(val, k)) out[k] = r.data;
        } else {
          issues.push(...r.issues);
        }
      }
      return issues.length ? { ok: false, issues } : { ok: true, data: out };
    });
  },
  union(options) {
    return new Schema((val, path) => {
      for (const opt of options) {
        const r = opt.safeParse(val, path);
        if (r.ok) return r;
      }
      return { ok: false, issues: [{ path: path.slice(), message: "no union branch matched" }] };
    });
  },
};

const OrderSchema = z.object({
  id: z.string().min(3).transform(s => s.toUpperCase()),
  kind: z.union([z.literal("buy"), z.literal("sell")]),
  items: z.array(z.object({
    sku: z.string().min(2),
    qty: z.number().int().min(1),
    price: z.number().min(0),
  })),
  coupon: z.string().min(4).optional(),
}).refine(o => o.items.length > 0, "items non-empty");

const good = OrderSchema.safeParse({
  id: "ord_7",
  kind: "buy",
  items: [{ sku: "A1", qty: 2, price: 9.5 }, { sku: "B2", qty: 1, price: 4 }],
});
const bad = OrderSchema.safeParse({
  id: "x",
  kind: "hold",
  items: [{ sku: "A", qty: 1.5, price: -2 }],
  coupon: "no",
});
const emptyItems = OrderSchema.safeParse({ id: "ord_8", kind: "sell", items: [] });

console.log(
  good.ok,
  good.data.id,
  good.data.items.reduce((s, it) => s + it.qty * it.price, 0),
  bad.ok,
  bad.issues.map(i => i.path.join(".") + "=" + i.message).join("|"),
  emptyItems.ok,
  emptyItems.issues[0].message
);
`,
  },

  {
    name: 'reactive-signals-proxy-store',
    src: `
let activeObserver = null;
const depMap = new WeakMap();

function getDeps(target, key) {
  let map = depMap.get(target);
  if (!map) { map = new Map(); depMap.set(target, map); }
  let set = map.get(key);
  if (!set) { set = new Set(); map.set(key, set); }
  return set;
}

function track(target, key) {
  if (activeObserver) {
    const deps = getDeps(target, key);
    deps.add(activeObserver);
    activeObserver.deps.add(deps);
  }
}

function trigger(target, key) {
  const map = depMap.get(target);
  if (!map) return;
  const deps = map.get(key);
  if (!deps) return;
  const runList = [...deps];
  for (const obs of runList) obs.invalidate();
}

function reactive(obj) {
  const cache = new WeakMap();
  return new Proxy(obj, {
    get(target, key, receiver) {
      track(target, key);
      const v = Reflect.get(target, key, receiver);
      if (v !== null && typeof v === "object") {
        let p = cache.get(v);
        if (!p) { p = reactive(v); cache.set(v, p); }
        return p;
      }
      return v;
    },
    set(target, key, value, receiver) {
      const prev = Reflect.get(target, key, receiver);
      const ok = Reflect.set(target, key, value, receiver);
      if (!Object.is(prev, value)) trigger(target, key);
      return ok;
    },
  });
}

function computed(fn) {
  let dirty = true;
  let value;
  const box = {};
  const observer = {
    deps: new Set(),
    invalidate() {
      if (!dirty) {
        dirty = true;
        trigger(box, "value");
      }
    },
  };
  return {
    get value() {
      track(box, "value");
      if (dirty) {
        for (const d of observer.deps) d.delete(observer);
        observer.deps.clear();
        const prev = activeObserver;
        activeObserver = observer;
        try {
          value = fn();
        } finally {
          activeObserver = prev;
        }
        dirty = false;
      }
      return value;
    },
  };
}

function effect(fn) {
  const observer = {
    deps: new Set(),
    invalidate() { run(); },
  };
  function run() {
    for (const d of observer.deps) d.delete(observer);
    observer.deps.clear();
    const prev = activeObserver;
    activeObserver = observer;
    try { fn(); } finally { activeObserver = prev; }
  }
  run();
}

const state = reactive({ count: 2, user: { name: "Ada" }, mult: 3 });
let sumRuns = 0;
let dblRuns = 0;
const doubled = computed(() => { dblRuns++; return state.count * 2; });
const scaled = computed(() => { sumRuns++; return doubled.value * state.mult; });

const log = [];
effect(() => {
  log.push(state.user.name + ":" + scaled.value);
});

const cachedRead = scaled.value;
state.count = 5;
state.count = 5; // no-op: Object.is equal
state.user.name = "Grace";
state.mult = 4;

console.log(cachedRead, scaled.value, dblRuns, sumRuns, log.join("|"));
`,
  },

  {
    name: 'async-effect-task-pipeline',
    src: `
async function mapConcurrent(items, limit, worker) {
  const results = new Array(items.length);
  let nextIdx = 0;
  let inFlight = 0;
  let maxSeen = 0;

  async function runner() {
    while (nextIdx < items.length) {
      const idx = nextIdx++;
      inFlight++;
      if (inFlight > maxSeen) maxSeen = inFlight;
      try {
        results[idx] = await worker(items[idx], idx);
      } finally {
        inFlight--;
      }
    }
  }

  const workers = [];
  const count = Math.min(limit, items.length);
  for (let i = 0; i < count; i++) workers.push(runner());
  await Promise.all(workers);
  return { results, maxSeen };
}

async function withRetry(fn, maxAttempts) {
  let lastErr;
  for (let attempt = 1; attempt <= maxAttempts; attempt++) {
    try {
      return await fn(attempt);
    } catch (e) {
      lastErr = e;
    }
  }
  throw lastErr;
}

function runDo(genFn) {
  return new Promise((resolve, reject) => {
    const gen = genFn();
    function step(method, arg) {
      let res;
      try {
        res = gen[method](arg);
      } catch (e) {
        reject(e);
        return;
      }
      if (res.done) {
        resolve(res.value);
      } else {
        Promise.resolve(res.value).then(
          val => step("next", val),
          err => step("throw", err)
        );
      }
    }
    step("next", undefined);
  });
}

async function main() {
  const { results, maxSeen } = await mapConcurrent([1, 2, 3, 4, 5, 6], 2, async (x) => {
    const a = await Promise.resolve(x * 10);
    return a + 1;
  });

  let attempts = 0;
  const recovered = await withRetry(async (n) => {
    attempts = n;
    if (n < 3) throw new Error("transient-" + n);
    return "ok@" + n;
  }, 4);

  const doResult = await runDo(function* () {
    const a = yield Promise.resolve(10);
    let fallback = 0;
    try {
      yield Promise.reject(new Error("inner-fail"));
    } catch (e) {
      fallback = e.message.length;
    }
    const b = yield Promise.resolve(a + fallback);
    return b * 2;
  });

  console.log(results.join(","), maxSeen <= 2, attempts, recovered, doResult);
}

main();
`,
  },

  {
    name: 'recursive-descent-query-parser',
    src: `
class Token {
  #kind;
  #value;
  constructor(kind, value) {
    this.#kind = kind;
    this.#value = value;
  }
  get kind() { return this.#kind; }
  get value() { return this.#value; }
}

function tokenize(input) {
  const rules = [
    ["ws", /\\s+/y],
    ["num", /\\d+(?:\\.\\d+)?/y],
    ["str", /"([^"\\\\]|\\\\.)*"/y],
    ["op", /==|!=|<=|>=|&&|\\|\\||[+\\-*\\/<>]/y],
    ["punct", /[().]/y],
    ["ident", /[a-zA-Z_]\\w*/y],
  ];
  const tokens = [];
  let pos = 0;
  while (pos < input.length) {
    let matched = false;
    for (const [kind, re] of rules) {
      re.lastIndex = pos;
      const m = re.exec(input);
      if (m) {
        if (kind !== "ws") {
          const val = kind === "num" ? Number(m[0]) : kind === "str" ? JSON.parse(m[0]) : m[0];
          tokens.push(new Token(kind, val));
        }
        pos = re.lastIndex;
        matched = true;
        break;
      }
    }
    if (!matched) throw new SyntaxError("Unexpected char at " + pos);
  }
  tokens.push(new Token("eof", ""));
  return tokens;
}

class LitNode {
  #val;
  constructor(val) { this.#val = val; }
  accept(v, env) { return v.visitLit(this.#val, env); }
}
class PathNode {
  #parts;
  constructor(parts) { this.#parts = parts; }
  accept(v, env) { return v.visitPath(this.#parts, env); }
}
class BinNode {
  #op; #left; #right;
  constructor(op, left, right) { this.#op = op; this.#left = left; this.#right = right; }
  accept(v, env) { return v.visitBin(this.#op, this.#left, this.#right, env); }
}

class Parser {
  #tokens; #pos = 0;
  constructor(tokens) { this.#tokens = tokens; }
  peek() { return this.#tokens[this.#pos]; }
  eat(kind, val) {
    const t = this.peek();
    if (t.kind !== kind || (val !== undefined && t.value !== val)) {
      throw new SyntaxError("Expected " + kind + " got " + t.kind + ":" + t.value);
    }
    this.#pos++;
    return t;
  }
  parse() {
    const expr = this.parseOr();
    this.eat("eof");
    return expr;
  }
  parseOr() {
    let left = this.parseAnd();
    while (this.peek().kind === "op" && this.peek().value === "||") {
      const op = this.eat("op").value;
      left = new BinNode(op, left, this.parseAnd());
    }
    return left;
  }
  parseAnd() {
    let left = this.parseCmp();
    while (this.peek().kind === "op" && this.peek().value === "&&") {
      const op = this.eat("op").value;
      left = new BinNode(op, left, this.parseCmp());
    }
    return left;
  }
  parseCmp() {
    let left = this.parseAdd();
    const ops = ["==", "!=", "<", "<=", ">", ">="];
    while (this.peek().kind === "op" && ops.includes(this.peek().value)) {
      const op = this.eat("op").value;
      left = new BinNode(op, left, this.parseAdd());
    }
    return left;
  }
  parseAdd() {
    let left = this.parseMul();
    while (this.peek().kind === "op" && (this.peek().value === "+" || this.peek().value === "-")) {
      const op = this.eat("op").value;
      left = new BinNode(op, left, this.parseMul());
    }
    return left;
  }
  parseMul() {
    let left = this.parsePrimary();
    while (this.peek().kind === "op" && (this.peek().value === "*" || this.peek().value === "/")) {
      const op = this.eat("op").value;
      left = new BinNode(op, left, this.parsePrimary());
    }
    return left;
  }
  parsePrimary() {
    const t = this.peek();
    if (t.kind === "num" || t.kind === "str") {
      this.#pos++;
      return new LitNode(t.value);
    }
    if (t.kind === "ident") {
      this.#pos++;
      if (t.value === "true") return new LitNode(true);
      if (t.value === "false") return new LitNode(false);
      const parts = [t.value];
      while (this.peek().kind === "punct" && this.peek().value === ".") {
        this.eat("punct", ".");
        parts.push(this.eat("ident").value);
      }
      return new PathNode(parts);
    }
    if (t.kind === "punct" && t.value === "(") {
      this.eat("punct", "(");
      const inner = this.parseOr();
      this.eat("punct", ")");
      return inner;
    }
    throw new SyntaxError("Bad primary: " + t.value);
  }
}

const evaluator = {
  visitLit(val) { return val; },
  visitPath(parts, env) {
    let cur = env;
    for (const p of parts) cur = cur == null ? undefined : cur[p];
    return cur;
  },
  visitBin(op, left, right, env) {
    if (op === "&&") return left.accept(this, env) && right.accept(this, env);
    if (op === "||") return left.accept(this, env) || right.accept(this, env);
    const l = left.accept(this, env);
    const r = right.accept(this, env);
    switch (op) {
      case "+": return l + r;
      case "-": return l - r;
      case "*": return l * r;
      case "/": return l / r;
      case "==": return l === r;
      case "!=": return l !== r;
      case "<": return l < r;
      case "<=": return l <= r;
      case ">": return l > r;
      case ">=": return l >= r;
    }
  },
};

const records = [
  { id: "r1", user: { role: "admin", age: 32 }, score: 85, bonus: 10 },
  { id: "r2", user: { role: "guest", age: 19 }, score: 95, bonus: 0 },
  { id: "r3", user: { role: "member", age: 27 }, score: 70, bonus: 25 },
];

const query = '(user.role == "admin" || user.age >= 25) && (score + bonus * 2) >= 100';
const ast = new Parser(tokenize(query)).parse();
const matched = records.filter(r => ast.accept(evaluator, r)).map(r => r.id);

let badSyntax = "";
try {
  new Parser(tokenize("1 + @")).parse();
} catch (e) {
  badSyntax = e.name + ":" + (typeof e.stack === "string" && e.stack.includes("tokenize"));
}

console.log(matched.join(","), badSyntax);
`,
  },
];

const workDir = mkdtempSync(join(tmpdir(), 'ibex3-real-libs-'));
let passed = 0;
let failed = 0;

function runIbexFile(srcPath, isTs) {
  if (AOT_MODE) {
    const binPath = srcPath + '.bin';
    const cArgs = ['--aot', srcPath, '-o', binPath];
    if (isTs) cArgs.push('--typescript');
    execFileSync(IBEX3C, cArgs, { encoding: 'utf8', stdio: 'pipe' });
    return execFileSync(binPath, [], { encoding: 'utf8', stdio: 'pipe' }).trim();
  }
  const ibcPath = srcPath + '.ibc';
  const cArgs = [srcPath, '-o', ibcPath];
  if (isTs) cArgs.push('--typescript');
  execFileSync(IBEX3C, cArgs, { encoding: 'utf8', stdio: 'pipe' });
  return execFileSync(IBEX3, [ibcPath], { encoding: 'utf8', stdio: 'pipe' }).trim();
}

try {
  // Run single-file library suites differentially against Node
  for (const suite of SINGLE_FILE_SUITES) {
    const srcPath = join(workDir, suite.name + '.js');
    writeFileSync(srcPath, suite.src);
    const expected = execFileSync('node', [srcPath], { encoding: 'utf8' }).trim();
    try {
      const actual = runIbexFile(srcPath, false);
      if (actual === expected) {
        passed++;
        console.log(`  PASS  ${suite.name}`);
      } else {
        failed++;
        console.log(`  FAIL  ${suite.name}\n        expected: ${JSON.stringify(expected)}\n        actual:   ${JSON.stringify(actual)}`);
      }
    } catch (err) {
      failed++;
      const msg = (err.stderr || err.stdout || err.message || String(err)).toString().trim();
      console.log(`  ERROR ${suite.name}: ${msg.split('\n')[0]}`);
    }
  }

  // Suite 5: Multi-file TypeScript ES module graph (barrel re-exports, live bindings, generics, enums)
  const modDir = join(workDir, 'ts-module-graph');
  mkdirSync(modDir, { recursive: true });
  writeFileSync(
    join(modDir, 'types.ts'),
    `
export enum Priority { Low = 1, Medium = 2, High = 3 }
export interface Task {
  readonly id: number;
  title: string;
  priority: Priority;
}
`
  );
  writeFileSync(
    join(modDir, 'store.ts'),
    `
import { Priority, type Task } from './types';

export let nextId: number = 1;

export class Repository<T extends { id: number }> {
  private items: T[] = [];
  add(item: T): void { this.items.push(item); }
  find(pred: (item: T) => boolean): T[] { return this.items.filter(pred); }
  count(): number { return this.items.length; }
}

export function createTask(title: string, priority: Priority): Task {
  const id = nextId++;
  return { id, title, priority };
}
`
  );
  writeFileSync(
    join(modDir, 'format.ts'),
    `
import { Priority, type Task } from './types';

export default function formatTask(t: Task): string {
  const label = t.priority === Priority.High ? "!" : t.priority === Priority.Medium ? "*" : ".";
  return \`#\${t.id}[\${label}]\${t.title}\`;
}
`
  );
  writeFileSync(
    join(modDir, 'index.ts'),
    `
export * from './types';
export { Repository, nextId, createTask } from './store';
export { default as formatTask } from './format';
`
  );
  const entryTs = join(modDir, 'main.ts');
  writeFileSync(
    entryTs,
    `
import { Priority, Repository, nextId, createTask, formatTask, type Task } from './index';

const before = nextId;
const repo = new Repository<Task>();
repo.add(createTask("ship", Priority.High));
repo.add(createTask("docs", Priority.Low));
repo.add(createTask("perf", Priority.Medium));
const after = nextId;
const urgent = repo.find(t => t.priority >= Priority.Medium).map(formatTask);
console.log(before, after, repo.count(), urgent.join("|"));
`
  );

  const expectedTs = '1 4 3 #1[!]ship|#3[*]perf';
  try {
    const actualTs = runIbexFile(entryTs, true);
    if (actualTs === expectedTs) {
      passed++;
      console.log(`  PASS  multi-file-ts-module-graph`);
    } else {
      failed++;
      console.log(`  FAIL  multi-file-ts-module-graph\n        expected: ${JSON.stringify(expectedTs)}\n        actual:   ${JSON.stringify(actualTs)}`);
    }
  } catch (err) {
    failed++;
    const msg = (err.stderr || err.stdout || err.message || String(err)).toString().trim();
    console.log(`  ERROR multi-file-ts-module-graph: ${msg.split('\n')[0]}`);
  }
} finally {
  rmSync(workDir, { recursive: true, force: true });
}

const mode = AOT_MODE ? 'AOT' : 'interpreter';
console.log(`\nReal-libs (${mode}): ${passed}/${passed + failed} passed, ${failed} failed.`);
if (failed > 0) process.exit(1);
