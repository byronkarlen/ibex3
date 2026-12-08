#!/usr/bin/env node
/**
 * Real-world messy application benchmark suite for ibex3 (vs Node.js and Bun).
 *
 * Exercises realistic, multi-layered applications beyond single-purpose libraries:
 *   1. react-tsx-native       — Native `ibex3c` multi-file `.tsx` app + VDOM diff/reconciler + SSR
 *   2. react-dom-ssr          — Real React 19 + `react-dom/server` (`renderToString`/`renderToStaticMarkup`)
 *   3. edge-api-hono          — Real Hono router + middleware + auth + JSON API worker
 *   4. graphql-engine         — Real GraphQL `buildSchema`/`parse`/`validate`/`executeSync`
 *   5. search-etl-minisearch  — Real MiniSearch full-text index + fuzzy search + JSON ETL
 *   6. css-linter-postcss     — Real PostCSS AST parse + 6 lint/autofix passes + CSS stringify
 *
 * Usage:
 *   node bench/real-apps.mjs [--samples 3] [--only react-dom-ssr,graphql-engine] [--bun] [--aot] [--pgo] [--no-detail] [--json out.json]
 */

import { execFileSync, spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { homedir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const IBEX3C = process.env.IBEX3C_BIN || join(ROOT, 'target/release/ibex3c');
const IBEX3 = process.env.IBEX3_BIN || join(ROOT, 'target/release/ibex3');
const CACHE = join(homedir(), '.cache', 'ibex3-real-apps');
const WORK = join(CACHE, 'work');

const args = process.argv.slice(2);
let samples = 3;
let only = null;
let runBun = false;
let runAot = false;
let runPgo = false;
let showDetail = true;
let jsonOut = null;

for (let i = 0; i < args.length; i++) {
  const a = args[i];
  if (a === '--samples') samples = Number(args[++i] || 3);
  else if (a === '--only') only = new Set(String(args[++i] || '').split(',').filter(Boolean));
  else if (a === '--bun') runBun = true;
  else if (a === '--aot') runAot = true;
  else if (a === '--pgo') runPgo = true;
  else if (a === '--no-detail') showDetail = false;
  else if (a === '--json') jsonOut = args[++i];
}

function hasCmd(cmd) {
  return spawnSync('which', [cmd], { stdio: 'ignore' }).status === 0;
}

if (!existsSync(IBEX3C) || !existsSync(IBEX3)) {
  console.error('Missing release binaries. Run: cargo build --release -p ibex-cli -p ibex-compiler-cli -p ibex-aot-rt');
  process.exit(1);
}
if (!hasCmd('bun')) {
  console.error('bun is required to bundle npm packages for parity across Node/Bun/ibex3.');
  process.exit(1);
}

mkdirSync(WORK, { recursive: true });
writeFileSync(
  join(WORK, 'mc-shim.mjs'),
  `globalThis.MessageChannel = class MessageChannel {
  constructor() {
    this.port1 = { onmessage: null };
    this.port2 = { postMessage: (msg) => { queueMicrotask(() => { if (this.port1.onmessage) this.port1.onmessage({ data: msg }); }); } };
  }
};
if (typeof globalThis.TextEncoder === 'undefined') {
  globalThis.TextEncoder = class TextEncoder {
    encode(str = '') {
      const out = [];
      for (let i = 0; i < str.length; i++) {
        let c = str.charCodeAt(i);
        if (c < 0x80) { out.push(c); }
        else if (c < 0x800) { out.push(0xc0 | (c >> 6), 0x80 | (c & 0x3f)); }
        else if (c >= 0xd800 && c <= 0xdbff && i + 1 < str.length) {
          const c2 = str.charCodeAt(++i);
          const cp = 0x10000 + (((c & 0x3ff) << 10) | (c2 & 0x3ff));
          out.push(0xf0 | (cp >> 18), 0x80 | ((cp >> 12) & 0x3f), 0x80 | ((cp >> 6) & 0x3f), 0x80 | (cp & 0x3f));
        } else {
          out.push(0xe0 | (c >> 12), 0x80 | ((c >> 6) & 0x3f), 0x80 | (c & 0x3f));
        }
      }
      return new Uint8Array(out);
    }
    encodeInto(src, dst) {
      const b = this.encode(src);
      const n = Math.min(b.length, dst.length);
      dst.set(b.subarray(0, n));
      return { read: src.length, written: n };
    }
  };
}
if (typeof globalThis.TextDecoder === 'undefined') {
  globalThis.TextDecoder = class TextDecoder {
    decode(u8) {
      if (!u8 || u8.length === 0) return '';
      let s = '';
      for (let i = 0; i < u8.length; i++) {
        const b = u8[i];
        if (b < 0x80) s += String.fromCharCode(b);
        else if ((b & 0xe0) === 0xc0) s += String.fromCharCode(((b & 0x1f) << 6) | (u8[++i] & 0x3f));
        else if ((b & 0xf0) === 0xe0) s += String.fromCharCode(((b & 0x0f) << 12) | ((u8[++i] & 0x3f) << 6) | (u8[++i] & 0x3f));
        else {
          const cp = (((b & 0x07) << 18) | ((u8[++i] & 0x3f) << 12) | ((u8[++i] & 0x3f) << 6) | (u8[++i] & 0x3f)) - 0x10000;
          s += String.fromCharCode(0xd800 | (cp >> 10), 0xdc00 | (cp & 0x3ff));
        }
      }
      return s;
    }
  };
}\n`
);
const pkgJsonPath = join(CACHE, 'package.json');
if (!existsSync(pkgJsonPath)) {
  writeFileSync(pkgJsonPath, JSON.stringify({ name: 'ibex3-real-apps', private: true, type: 'module' }, null, 2));
}
const REQUIRED_PKGS = [
  'react', 'react-dom', 'graphql', 'minisearch', 'postcss', 'hono',
  'prettier', '@msgpack/msgpack', 'fast-xml-parser', 'papaparse', 'd3-delaunay', 'rbush',
];
const missing = REQUIRED_PKGS.filter((p) => !existsSync(join(CACHE, 'node_modules', p)));
if (missing.length > 0) {
  console.log(`Installing ${missing.length} app packages into ${CACHE}...`);
  execFileSync('npm', ['install', '--no-audit', '--no-fund', ...missing], { cwd: CACHE, stdio: 'inherit' });
}

const APPS = [
  {
    name: 'react-tsx-native',
    nativeTsxPath: join(ROOT, 'bench/apps/mini-react-runtime.tsx'),
    code: null, // compiled directly from nativeTsxPath by ibex3c, bundled via bun for node/bun
  },
  {
    name: 'react-dom-ssr',
    code: `
import './mc-shim.mjs';
import React from 'react';
import { renderToStaticMarkup, renderToString } from 'react-dom/server';
import {
  createDashboardComponents,
  createInitialState,
  dashboardReducer,
  generateSeedPayloadJson,
  SAMPLE_ACTIONS,
} from '${join(ROOT, 'bench/apps/sloppy-react-dashboard.tsx').replace(/\\/g, '/')}';

const { DashboardApp } = createDashboardComponents(React);
const seedJson = generateSeedPayloadJson(120);

function benchRun() {
  let state = createInitialState(seedJson);
  let totalBytes = renderToString(React.createElement(DashboardApp, { state })).length;
  let markupBytes = 0;
  for (let i = 0; i < SAMPLE_ACTIONS.length; i++) {
    state = dashboardReducer(state, SAMPLE_ACTIONS[i]);
    if (i % 4 === 0) {
      totalBytes += renderToString(React.createElement(DashboardApp, { state })).length;
    } else {
      markupBytes += renderToStaticMarkup(React.createElement(DashboardApp, { state })).length;
    }
  }
  return 'ssr=' + totalBytes + ' static=' + markupBytes + ' tick=' + state.tick;
}

const t0 = Date.now();
const check = benchRun();
const ms = Date.now() - t0;
console.log(JSON.stringify({ name: 'react-dom-ssr', ms, check }));
`,
  },
  {
    name: 'edge-api-hono',
    code: `
// Minimal pure-JS Fetch primitives so Hono executes identically on ibex3, Node, and Bun
// without relying on host network/Web APIs.
class MiniHeaders {
  constructor(init) {
    this._m = new Map();
    if (init instanceof MiniHeaders) {
      for (const [k, v] of init._m) this._m.set(k, v);
    } else if (Array.isArray(init)) {
      for (const [k, v] of init) this.append(k, v);
    } else if (init && typeof init === 'object') {
      for (const k of Object.keys(init)) this.set(k, init[k]);
    }
  }
  get(k) { const v = this._m.get(String(k).toLowerCase()); return v === undefined ? null : v; }
  set(k, v) { this._m.set(String(k).toLowerCase(), String(v)); }
  append(k, v) {
    const lk = String(k).toLowerCase();
    const prev = this._m.get(lk);
    this._m.set(lk, prev ? prev + ', ' + String(v) : String(v));
  }
  has(k) { return this._m.has(String(k).toLowerCase()); }
  delete(k) { this._m.delete(String(k).toLowerCase()); }
  forEach(fn) { for (const [k, v] of this._m) fn(v, k, this); }
  entries() { return this._m.entries(); }
  [Symbol.iterator]() { return this._m.entries(); }
}

class MiniRequest {
  constructor(url, init = {}) {
    this.url = String(url);
    this.method = (init.method || 'GET').toUpperCase();
    this.headers = new MiniHeaders(init.headers);
    this._body = init.body != null ? String(init.body) : '';
  }
  async text() { return this._body; }
  async json() { return JSON.parse(this._body || '{}'); }
  clone() { return new MiniRequest(this.url, { method: this.method, headers: this.headers, body: this._body }); }
}

class MiniResponse {
  constructor(body, init = {}) {
    this._body = body == null ? '' : String(body);
    this.status = init.status ?? 200;
    this.statusText = init.statusText ?? 'OK';
    this.ok = this.status >= 200 && this.status < 300;
    this.headers = new MiniHeaders(init.headers);
  }
  async text() { return this._body; }
  async json() { return JSON.parse(this._body); }
  static json(data, init = {}) {
    const h = new MiniHeaders(init.headers);
    if (!h.has('content-type')) h.set('content-type', 'application/json; charset=UTF-8');
    return new MiniResponse(JSON.stringify(data), { ...init, headers: h });
  }
}

globalThis.Headers = MiniHeaders;
globalThis.Request = MiniRequest;
globalThis.Response = MiniResponse;

const { Hono } = await import('hono');

const app = new Hono();
const db = new Map();
for (let i = 1; i <= 80; i++) {
  db.set(String(i), {
    id: String(i),
    sku: 'SKU-' + (1000 + i),
    name: 'Widget Model ' + i,
    category: ['compute', 'storage', 'network', 'security'][i % 4],
    priceCents: 999 + (i * 137) % 15000,
    stock: (i * 7) % 60,
    tags: ['v' + (i % 3), i % 2 === 0 ? 'edge' : 'core'],
  });
}

// Middleware: request-id + simple token auth + timing header
app.use('*', async (c, next) => {
  const reqId = c.req.header('x-req-id') || 'anon';
  c.set('reqId', reqId);
  await next();
  c.header('x-served-by', 'ibex-edge');
  c.header('x-req-id', reqId);
});

app.use('/api/*', async (c, next) => {
  const tok = c.req.header('authorization') || '';
  if (!tok.startsWith('Bearer edge-')) {
    return c.json({ error: 'unauthorized' }, 401);
  }
  await next();
});

app.get('/health', (c) => c.json({ ok: true, items: db.size }));

app.get('/api/items', (c) => {
  const cat = c.req.query('category') || '';
  const minP = Number(c.req.query('minPrice') || '0');
  const limit = Number(c.req.query('limit') || '10');
  const out = [];
  for (const item of db.values()) {
    if (cat && item.category !== cat) continue;
    if (item.priceCents < minP) continue;
    out.push(item);
    if (out.length >= limit) break;
  }
  return c.json({ reqId: c.get('reqId'), count: out.length, items: out });
});

app.get('/api/items/:id', (c) => {
  const item = db.get(c.req.param('id'));
  if (!item) return c.json({ error: 'not_found' }, 404);
  return c.json({ reqId: c.get('reqId'), item });
});

app.post('/api/items', async (c) => {
  const body = await c.req.json();
  if (!body || typeof body.name !== 'string' || typeof body.priceCents !== 'number') {
    return c.json({ error: 'invalid_payload' }, 400);
  }
  const id = String(db.size + 1);
  const rec = { id, sku: 'SKU-' + (2000 + db.size), ...body };
  db.set(id, rec);
  return c.json({ created: rec }, 201);
});

app.get('/pages/catalog/:cat', (c) => {
  const cat = c.req.param('cat');
  let html = '<html><body><h1>' + cat + '</h1><ul>';
  for (const item of db.values()) {
    if (item.category === cat) html += '<li>' + item.sku + ': ' + item.name + ' ($' + (item.priceCents / 100).toFixed(2) + ')</li>';
  }
  html += '</ul></body></html>';
  return c.html(html);
});

async function benchRun() {
  let okCount = 0, errCount = 0, totalBytes = 0;
  const auth = { authorization: 'Bearer edge-secret-42', 'x-req-id': 'r-1' };
  const cats = ['compute', 'storage', 'network', 'security'];
  for (let i = 0; i < 360; i++) {
    let req;
    const mod = i % 6;
    if (mod === 0) {
      req = new MiniRequest('https://edge.local/api/items?category=' + cats[i % 4] + '&minPrice=2000&limit=8', { headers: { ...auth, 'x-req-id': 'r-' + i } });
    } else if (mod === 1) {
      req = new MiniRequest('https://edge.local/api/items/' + ((i % 85) + 1), { headers: { ...auth, 'x-req-id': 'r-' + i } });
    } else if (mod === 2) {
      req = new MiniRequest('https://edge.local/api/items', {
        method: 'POST',
        headers: { ...auth, 'content-type': 'application/json', 'x-req-id': 'r-' + i },
        body: JSON.stringify({ name: 'Dynamic Item ' + i, category: cats[i % 4], priceCents: 1500 + i * 10, stock: 5, tags: ['new'] }),
      });
    } else if (mod === 3) {
      req = new MiniRequest('https://edge.local/pages/catalog/' + cats[i % 4], { headers: { 'x-req-id': 'r-' + i } });
    } else if (mod === 4) {
      req = new MiniRequest('https://edge.local/api/items/1', { headers: { authorization: 'Bearer bad' } });
    } else {
      req = new MiniRequest('https://edge.local/health');
    }
    const res = await app.fetch(req);
    const txt = await res.text();
    totalBytes += txt.length;
    if (res.ok) okCount++; else errCount++;
  }
  return 'ok=' + okCount + ' err=' + errCount + ' bytes=' + totalBytes + ' db=' + db.size;
}

const t0 = Date.now();
const check = await benchRun();
const ms = Date.now() - t0;
console.log(JSON.stringify({ name: 'edge-api-hono', ms, check }));
`,
  },
  {
    name: 'graphql-engine',
    code: `
import { buildSchema, parse, validate, executeSync } from 'graphql';
if (typeof globalThis.AbortController === 'undefined') {
  globalThis.AbortController = class AbortController {
    constructor() { this.signal = { aborted: false, reason: undefined, addEventListener() {}, removeEventListener() {} }; }
    abort(r) { this.signal.aborted = true; this.signal.reason = r; }
  };
}

const schema = buildSchema(\`
  enum Priority { LOW MEDIUM HIGH CRITICAL }
  type User { id: ID! login: String! role: String! }
  type Comment { id: ID! author: User! body: String! likes: Int! }
  type Issue {
    id: ID!
    number: Int!
    title: String!
    priority: Priority!
    open: Boolean!
    labels: [String!]!
    author: User!
    comments(limit: Int = 5): [Comment!]!
  }
  type Repo {
    id: ID!
    name: String!
    stars: Int!
    issues(openOnly: Boolean, priority: Priority, limit: Int = 10): [Issue!]!
    issueCount(openOnly: Boolean): Int!
  }
  type Query {
    repo(name: String!): Repo
    searchIssues(term: String!, limit: Int = 10): [Issue!]!
    stats: String!
  }
\`);

const users = Array.from({ length: 12 }, (_, i) => ({
  id: 'u' + i,
  login: 'dev_' + i,
  role: i % 3 === 0 ? 'maintainer' : 'contributor',
}));
const priorities = ['LOW', 'MEDIUM', 'HIGH', 'CRITICAL'];
const repos = ['ibex3', 'edge-kit', 'ui-core'].map((name, ri) => {
  const issues = Array.from({ length: 60 }, (_, ii) => ({
    id: name + '-i' + ii,
    number: 100 + ii,
    title: 'Fix ' + ['parser', 'gc', 'aot', 'regexp', 'tsx', 'router'][ii % 6] + ' edge case #' + ii,
    priority: priorities[(ri + ii) % 4],
    open: ii % 3 !== 0,
    labels: ['area:' + ['vm', 'compiler', 'web'][ii % 3], ii % 2 === 0 ? 'perf' : 'bug'],
    author: users[(ri * 5 + ii) % users.length],
    _comments: Array.from({ length: 3 }, (_, ci) => ({
      id: name + '-c' + ii + '-' + ci,
      author: users[(ii + ci + 1) % users.length],
      body: 'Reviewed trace for issue #' + (100 + ii) + ' step ' + ci,
      likes: (ii + ci * 3) % 15,
    })),
    comments({ limit }) { return this._comments.slice(0, limit); },
  }));
  return {
    id: 'r' + ri,
    name,
    stars: 4200 + ri * 1111,
    _issues: issues,
    issues({ openOnly, priority, limit }) {
      let list = this._issues;
      if (openOnly) list = list.filter((x) => x.open);
      if (priority) list = list.filter((x) => x.priority === priority);
      return list.slice(0, limit);
    },
    issueCount({ openOnly }) {
      return openOnly ? this._issues.filter((x) => x.open).length : this._issues.length;
    },
  };
});

const rootValue = {
  repo({ name }) { return repos.find((r) => r.name === name) || null; },
  searchIssues({ term, limit }) {
    const t = term.toLowerCase();
    const out = [];
    for (const r of repos) {
      for (const is of r._issues) {
        if (is.title.toLowerCase().includes(t)) {
          out.push(is);
          if (out.length >= limit) return out;
        }
      }
    }
    return out;
  },
  stats() { return repos.map((r) => r.name + ':' + r._issues.length).join(','); },
};

const QUERY_A = \`
  fragment IssueFields on Issue {
    id number title priority open labels
    author { login role }
    comments(limit: $cLimit) { id body likes author { login } }
  }
  query RepoBoard($repo: String!, $prio: Priority, $cLimit: Int!, $withStats: Boolean!) {
    main: repo(name: $repo) {
      name stars
      openTotal: issueCount(openOnly: true)
      issues(openOnly: true, priority: $prio, limit: 12) { ...IssueFields }
    }
    stats @include(if: $withStats)
  }
\`;

const QUERY_B = \`
  query Search($term: String!, $limit: Int!) {
    searchIssues(term: $term, limit: $limit) {
      id number title priority author { login }
    }
  }
\`;

function benchRun() {
  let nodes = 0, errors = 0, jsonBytes = 0;
  const repoNames = ['ibex3', 'edge-kit', 'ui-core'];
  const terms = ['parser', 'gc', 'aot', 'regexp', 'tsx'];
  for (let i = 0; i < 36; i++) {
    const docA = parse(QUERY_A);
    const vA = validate(schema, docA);
    errors += vA.length;
    const resA = executeSync({
      schema,
      document: docA,
      rootValue,
      variableValues: {
        repo: repoNames[i % 3],
        prio: i % 2 === 0 ? priorities[i % 4] : null,
        cLimit: 2 + (i % 2),
        withStats: i % 2 === 0,
      },
    });
    if (resA.errors) errors += resA.errors.length;
    nodes += resA.data.main.issues.length;
    jsonBytes += JSON.stringify(resA.data).length;

    const docB = parse(QUERY_B);
    const resB = executeSync({
      schema,
      document: docB,
      rootValue,
      variableValues: { term: terms[i % terms.length], limit: 8 },
    });
    nodes += resB.data.searchIssues.length;
    jsonBytes += JSON.stringify(resB.data).length;
  }
  return 'nodes=' + nodes + ' err=' + errors + ' bytes=' + jsonBytes;
}

const t0 = Date.now();
const check = benchRun();
const ms = Date.now() - t0;
console.log(JSON.stringify({ name: 'graphql-engine', ms, check }));
`,
  },
  {
    name: 'search-etl-minisearch',
    code: `
import MiniSearch from 'minisearch';

const TOPICS = ['kubernetes', 'postgres', 'typescript', 'webassembly', 'compiler', 'garbage', 'snapshot', 'tls', 'routing', 'markdown'];
const ADJS = ['fast', 'deterministic', 'compact', 'incremental', 'distributed', 'lockfree', 'typed', 'sandboxed', 'streaming', 'resilient'];
const NOUNS = ['engine', 'pipeline', 'cache', 'index', 'worker', 'scheduler', 'parser', 'validator', 'proxy', 'runtime'];
const CATEGORIES = ['infra', 'lang', 'web', 'data', 'security'];

const rawDocs = [];
for (let i = 0; i < 1000; i++) {
  const t1 = TOPICS[i % TOPICS.length];
  const t2 = TOPICS[(i * 7 + 3) % TOPICS.length];
  const adj = ADJS[(i * 3) % ADJS.length];
  const noun = NOUNS[(i * 5 + 1) % NOUNS.length];
  rawDocs.push({
    id: i + 1,
    title: '  ' + adj + ' ' + t1 + ' ' + noun + ' #' + i + '  ',
    body: 'Building a ' + adj + ' ' + t1 + ' and ' + t2 + ' ' + noun + ' with low latency, bounded memory, and zero-copy parsing.',
    category: CATEGORIES[i % CATEGORIES.length],
    score: ((i * 37) % 100) / 10,
    tags: [t1, t2, i % 4 === 0 ? 'featured' : 'standard'],
  });
}
const rawPayload = JSON.stringify({ records: rawDocs });

function benchRun() {
  // 1. JSON ETL parse + normalize + dedupe
  const parsed = JSON.parse(rawPayload);
  const docs = parsed.records.map((r) => ({
    id: r.id,
    title: r.title.trim(),
    body: r.body,
    category: r.category,
    score: r.score,
    tagsText: r.tags.join(' '),
  }));

  // 2. Full-text index build
  const ms = new MiniSearch({
    fields: ['title', 'body', 'tagsText'],
    storeFields: ['title', 'category', 'score'],
    searchOptions: { boost: { title: 2 }, fuzzy: 0.2, prefix: true },
  });
  ms.addAll(docs);

  // 3. Query workload + facet aggregation + JSON output
  const queries = [
    'deterministic compiler', 'postgres cache', 'typescript parser', 'webassembly runtime',
    'sandbxed worker', 'kubernets routing', 'snapshot engine', 'streaming markdown',
    'lockfree', 'tls proxy', 'incremental index', 'resilient pipeline',
  ];
  let totalHits = 0;
  const facets = Object.create(null);
  let outBytes = 0;
  for (let round = 0; round < 6; round++) {
    for (let q = 0; q < queries.length; q++) {
      const hits = ms.search(queries[q]);
      totalHits += hits.length;
      const top = hits.slice(0, 5);
      for (const h of top) facets[h.category] = (facets[h.category] || 0) + 1;
      outBytes += JSON.stringify({ q: queries[q], n: hits.length, top }).length;
    }
  }
  const fKeys = Object.keys(facets).sort().map((k) => k + '=' + facets[k]).join(',');
  return 'hits=' + totalHits + ' bytes=' + outBytes + ' facets=' + fKeys;
}

const t0 = Date.now();
const check = benchRun();
const ms = Date.now() - t0;
console.log(JSON.stringify({ name: 'search-etl-minisearch', ms, check }));
`,
  },
  {
    name: 'css-linter-postcss',
    code: `
import postcss from 'postcss';

function buildStylesheet(ruleCount) {
  const parts = [':root { --brand: #336699; --bg: #ffffff; --fg: #112233; --unused-token: 42px; }'];
  const colors = ['#ff00aa', '#AABBCC', '#112233', '#ffffff', '#000000', 'rgb(10, 20, 30)'];
  for (let i = 0; i < ruleCount; i++) {
    const sel = '.card-' + (i % 40) + ' > .item-' + (i % 12) + ':hover';
    parts.push(
      sel + ' {' +
      ' color: ' + colors[i % colors.length] + ';' +
      ' background-color: var(--bg);' +
      ' padding: ' + (4 + (i % 12)) + 'px ' + (8 + (i % 16)) + 'px;' +
      (i % 5 === 0 ? ' -webkit-transform: translateZ(0);' : '') +
      (i % 7 === 0 ? ' margin: 0px !important;' : ' margin: 4px 8px;') +
      ' border-radius: ' + (i % 8) + 'px;' +
      ' }'
    );
    if (i % 25 === 0) {
      parts.push('@media (max-width: ' + (600 + (i % 4) * 160) + 'px) { .card-' + (i % 40) + ' { display: grid; gap: 12px; } }');
    }
  }
  return parts.join('\\n');
}

const CSS_SRC = buildStylesheet(750);

function benchRun() {
  const root = postcss.parse(CSS_SRC);
  let importantCount = 0;
  let vendorCount = 0;
  let hexNormalized = 0;
  let dupProps = 0;
  const definedVars = new Set();
  const usedVars = new Set();

  root.walkRules((rule) => {
    const seen = new Set();
    rule.walkDecls((decl) => {
      if (decl.prop.startsWith('--')) definedVars.add(decl.prop);
      if (decl.prop.startsWith('-webkit-') || decl.prop.startsWith('-moz-')) vendorCount++;
      if (decl.important) importantCount++;
      if (seen.has(decl.prop)) dupProps++;
      seen.add(decl.prop);
      const varMatch = decl.value.match(/var\\((--[a-z0-9-]+)\\)/i);
      if (varMatch) usedVars.add(varMatch[1]);
      if (/^#[0-9a-fA-F]{6}$/.test(decl.value)) {
        const low = decl.value.toLowerCase();
        if (low[1] === low[2] && low[3] === low[4] && low[5] === low[6]) {
          decl.value = '#' + low[1] + low[3] + low[5];
          hexNormalized++;
        }
      }
      if (decl.value === '0px') decl.value = '0';
    });
  });

  let unusedVars = 0;
  for (const v of definedVars) if (!usedVars.has(v)) unusedVars++;
  const printed = root.toString();
  return 'len=' + printed.length + ' imp=' + importantCount + ' vend=' + vendorCount + ' hex=' + hexNormalized + ' dup=' + dupProps + ' unused=' + unusedVars;
}

const t0 = Date.now();
const check = benchRun();
const ms = Date.now() - t0;
console.log(JSON.stringify({ name: 'css-linter-postcss', ms, check }));
`,
  },
  {
    name: 'prettier-format-js',
    code: `
import * as prettier from 'prettier/standalone';
import babelPlugin from 'prettier/plugins/babel';
import estreePlugin from 'prettier/plugins/estree';

function buildMessyJs(blocks) {
  const parts = [];
  for (let i = 0; i < blocks; i++) {
    parts.push(
      'export async function handle_' + i + '(req,{limit=20,cursor=null,tags=[]}={}) {' +
      'const rows=(req?.items??[]).filter(x=>x&&x.score>' + (i % 5) + '&&!x.archived).map((x,idx)=>({id:x.id,idx,label:x.name+" #"+idx,meta:{...x.meta,tags:[...tags,x.kind]}}));' +
      'let total=0;for(const r of rows){total+=r.idx%2===0?r.idx*3:r.idx+1;}' +
      'return {ok:true,cursor,limit,total,count:rows.length,preview:rows.slice(0,3)};}'
    );
  }
  return parts.join('\\n');
}

const INPUT_JS = buildMessyJs(32);

async function benchRun() {
  const formatted = await prettier.format(INPUT_JS, {
    parser: 'babel',
    plugins: [babelPlugin, estreePlugin],
    printWidth: 88,
    singleQuote: true,
    trailingComma: 'all',
  });
  const lines = formatted.split('\\n').length;
  return 'len=' + formatted.length + ' lines=' + lines + ' head=' + formatted.slice(0, 32);
}

const t0 = Date.now();
benchRun().then((check) => {
  const ms = Date.now() - t0;
  console.log(JSON.stringify({ name: 'prettier-format-js', ms, check }));
});
`,
  },
  {
    name: 'async-sse-pipeline',
    code: `
// Realistic AI/Agent streaming pipeline: concurrent AsyncGenerators yielding chunked
// SSE + NDJSON frames, partial-line buffering, JSON delta assembly, tool-call validation,
// and async/await middleware across Promise.all workers.

function makeSsePayload(streamId, events) {
  const chunks = [];
  let buf = '';
  for (let i = 0; i < events; i++) {
    const ev = i % 9 === 0
      ? { type: 'tool_call', id: 'tc_' + streamId + '_' + i, name: 'search_docs', args: { q: 'topic-' + (i % 7), topK: 5 } }
      : i % 9 === 1
      ? { type: 'tool_result', id: 'tc_' + streamId + '_' + (i - 1), ok: true, rows: [i, i + 1, i + 2] }
      : { type: 'text_delta', seq: i, delta: 'token_' + streamId + '_' + i + ' ' };
    buf += 'event: ' + ev.type + '\\ndata: ' + JSON.stringify(ev) + '\\n\\n';
    // Split at irregular chunk boundaries (not aligned with newlines!)
    while (buf.length >= 73) {
      chunks.push(buf.slice(0, 73));
      buf = buf.slice(73);
    }
  }
  if (buf.length) chunks.push(buf);
  return chunks;
}

async function* chunkStream(chunks) {
  for (let i = 0; i < chunks.length; i++) {
    await Promise.resolve();
    yield chunks[i];
  }
}

async function* parseSse(stream) {
  let pending = '';
  for await (const chunk of stream) {
    pending += chunk;
    let sep;
    while ((sep = pending.indexOf('\\n\\n')) !== -1) {
      const frame = pending.slice(0, sep);
      pending = pending.slice(sep + 2);
      let eventType = 'message';
      let data = '';
      const lines = frame.split('\\n');
      for (let i = 0; i < lines.length; i++) {
        const l = lines[i];
        if (l.startsWith('event: ')) eventType = l.slice(7);
        else if (l.startsWith('data: ')) data += l.slice(6);
      }
      if (data) yield { eventType, payload: JSON.parse(data) };
    }
  }
}

async function runMiddleware(ctx, stack) {
  let idx = -1;
  async function dispatch(i) {
    if (i <= idx) throw new Error('next() called multiple times');
    idx = i;
    const fn = stack[i];
    if (!fn) return ctx;
    return await fn(ctx, () => dispatch(i + 1));
  }
  return dispatch(0);
}

async function processAgentStream(streamId, chunks) {
  let textLen = 0, toolCalls = 0, toolOk = 0, checksum = 0;
  const middlewares = [
    async (ctx, next) => { ctx.seen = (ctx.seen || 0) + 1; return await next(); },
    async (ctx, next) => { if (ctx.payload.type === 'tool_call') ctx.valid = Boolean(ctx.payload.name); return await next(); },
  ];
  for await (const msg of parseSse(chunkStream(chunks))) {
    const ctx = await runMiddleware(msg, middlewares);
    const p = ctx.payload;
    if (p.type === 'text_delta') {
      textLen += p.delta.length;
      checksum = (checksum + p.seq * 7) % 1000003;
    } else if (p.type === 'tool_call' && ctx.valid) {
      toolCalls++;
    } else if (p.type === 'tool_result' && p.ok) {
      toolOk++;
      checksum = (checksum + p.rows[0] + p.rows[1] + p.rows[2]) % 1000003;
    }
  }
  return { streamId, textLen, toolCalls, toolOk, checksum };
}

const STREAMS = Array.from({ length: 16 }, (_, id) => makeSsePayload(id, 140));

async function benchRun() {
  const results = await Promise.all(STREAMS.map((chunks, id) => processAgentStream(id, chunks)));
  let text = 0, tc = 0, tok = 0, chk = 0;
  for (const r of results) {
    text += r.textLen; tc += r.toolCalls; tok += r.toolOk; chk = (chk + r.checksum) % 1000003;
  }
  return 'streams=' + results.length + ' text=' + text + ' tc=' + tc + ' ok=' + tok + ' chk=' + chk;
}

const t0 = Date.now();
const check = await benchRun();
const ms = Date.now() - t0;
console.log(JSON.stringify({ name: 'async-sse-pipeline', ms, check }));
`,
  },
  {
    name: 'protocols-msgpack-xml-csv',
    code: `
import './mc-shim.mjs';
import { encode, decode } from '@msgpack/msgpack';
import { XMLParser, XMLBuilder } from 'fast-xml-parser';
import Papa from 'papaparse';

const records = [];
for (let i = 0; i < 450; i++) {
  records.push({
    id: i + 1,
    sku: 'PROD-' + (10000 + i),
    name: 'Precision Sensor #' + i,
    price: Math.round((19.95 + (i * 1.37) % 500) * 100) / 100,
    inStock: i % 5 !== 0,
    dims: { w: 10 + (i % 9), h: 5 + (i % 7), d: 2 + (i % 4) },
    tags: ['iot', 'rev' + (i % 4), i % 3 === 0 ? 'pro' : 'std'],
    readings: [i * 0.5, (i % 17) * 1.25, -3.5, 42.125],
  });
}

// Build XML & CSV fixtures deterministically
const xmlParts = ['<catalog version="2">'];
const csvParts = ['id,sku,name,price,inStock,category'];
for (let i = 0; i < 350; i++) {
  const r = records[i];
  xmlParts.push(
    '<item id="' + r.id + '" stock="' + r.inStock + '">' +
    '<sku>' + r.sku + '</sku><name>' + r.name + '</name><price>' + r.price + '</price>' +
    '<tags><tag>' + r.tags[0] + '</tag><tag>' + r.tags[1] + '</tag></tags></item>'
  );
  csvParts.push(r.id + ',' + r.sku + ',"' + r.name + ', gen2",' + r.price + ',' + r.inStock + ',cat' + (i % 6));
}
xmlParts.push('</catalog>');
const XML_SRC = xmlParts.join('\\n');
const CSV_SRC = csvParts.join('\\n');

function benchRun() {
  // 1. MsgPack binary roundtrip (Uint8Array / DataView / UTF-8)
  let mpBytes = 0, mpSum = 0;
  for (let round = 0; round < 4; round++) {
    const bin = encode({ batch: round, records });
    mpBytes += bin.byteLength;
    const back = decode(bin);
    mpSum += back.records.length + Math.round(back.records[round * 10].price * 100);
  }

  // 2. XML parse -> transform -> XML build
  const parser = new XMLParser({ ignoreAttributes: false, attributeNamePrefix: '@' });
  const builder = new XMLBuilder({ ignoreAttributes: false, attributeNamePrefix: '@' });
  const xmlObj = parser.parse(XML_SRC);
  const items = xmlObj.catalog.item;
  let xmlPriceSum = 0;
  for (let i = 0; i < items.length; i++) xmlPriceSum += Number(items[i].price);
  const xmlOut = builder.build(xmlObj);

  // 3. CSV parse with dynamicTyping + headers
  const csvRes = Papa.parse(CSV_SRC, { header: true, dynamicTyping: true, skipEmptyLines: true });
  let csvSum = 0;
  for (let i = 0; i < csvRes.data.length; i++) csvSum += csvRes.data[i].price;

  return 'mp=' + mpBytes + '/' + mpSum + ' xml=' + items.length + '/' + xmlOut.length + '/' + Math.round(xmlPriceSum) + ' csv=' + csvRes.data.length + '/' + Math.round(csvSum);
}

const t0 = Date.now();
const check = benchRun();
const ms = Date.now() - t0;
console.log(JSON.stringify({ name: 'protocols-msgpack-xml-csv', ms, check }));
`,
  },
  {
    name: 'spatial-delaunay-rbush',
    code: `
import { Delaunay } from 'd3-delaunay';
import RBush from 'rbush';

function makePoints(n) {
  const coords = new Float64Array(n * 2);
  let s = 123456789;
  for (let i = 0; i < n; i++) {
    s = (Math.imul(s, 1664525) + 1013904223) >>> 0;
    const x = (s / 4294967296) * 1000.0;
    s = (Math.imul(s, 1664525) + 1013904223) >>> 0;
    const y = (s / 4294967296) * 1000.0;
    coords[i * 2] = x;
    coords[i * 2 + 1] = y;
  }
  return coords;
}

const COORDS = makePoints(4500);

function benchRun() {
  // 1. Delaunay triangulation + Voronoi neighbor queries (heavy Float64/Int32 geometry)
  const del = new Delaunay(COORDS);
  const triCount = del.triangles.length / 3;
  const hullLen = del.hull.length;
  let nearestSum = 0;
  for (let i = 0; i < 600; i++) {
    const qx = ((i * 73) % 1000) + 0.5;
    const qy = ((i * 137) % 1000) + 0.5;
    nearestSum += del.find(qx, qy);
  }
  const vor = del.voronoi([0, 0, 1000, 1000]);
  let polyVerts = 0;
  for (let i = 0; i < 1000; i++) {
    const poly = vor.cellPolygon(i);
    if (poly) polyVerts += poly.length;
  }

  // 2. RBush R-tree bulk load + 800 spatial box queries
  const tree = new RBush(9);
  const boxes = [];
  for (let i = 0; i < 3500; i++) {
    const x = COORDS[i * 2], y = COORDS[i * 2 + 1];
    boxes.push({ minX: x, minY: y, maxX: x + 12 + (i % 15), maxY: y + 12 + (i % 11), id: i });
  }
  tree.load(boxes);
  let hits = 0;
  for (let i = 0; i < 800; i++) {
    const qx = (i * 53) % 950;
    const qy = (i * 97) % 950;
    hits += tree.search({ minX: qx, minY: qy, maxX: qx + 45, maxY: qy + 45 }).length;
  }

  return 'tri=' + triCount + ' hull=' + hullLen + ' near=' + nearestSum + ' verts=' + polyVerts + ' hits=' + hits;
}

const t0 = Date.now();
const check = benchRun();
const ms = Date.now() - t0;
console.log(JSON.stringify({ name: 'spatial-delaunay-rbush', ms, check }));
`,
  },
];

function median(arr) {
  const s = [...arr].sort((a, b) => a - b);
  return s[Math.floor(s.length / 2)];
}

function parseJsonLine(out) {
  const lines = out.trim().split('\n');
  for (let i = lines.length - 1; i >= 0; i--) {
    const l = lines[i].trim();
    if (l.startsWith('{') && l.endsWith('}')) {
      try { return JSON.parse(l); } catch {}
    }
  }
  return null;
}

function parseStats(stderr) {
  const stats = {};
  const m = stderr.match(/stats:\s+(.+)/);
  if (m) {
    for (const part of m[1].trim().split(/\s+/)) {
      const [k, v] = part.split('=');
      if (k && v !== undefined) stats[k] = v;
    }
  }
  const detailLines = stderr.split('\n').filter((l) => l.startsWith('stats-detail:') || l.startsWith('  top_'));
  return { stats, detailLines };
}

function runTimed(cmd, cmdArgs, cwd) {
  const t0 = performance.now();
  const r = spawnSync(cmd, cmdArgs, { cwd, encoding: 'utf8', timeout: 60000 });
  const wallMs = performance.now() - t0;
  if (r.status !== 0) {
    return { ok: false, error: (r.stderr || r.stdout || `exit ${r.status}`).trim().slice(0, 600), wallMs };
  }
  const parsed = parseJsonLine(r.stdout);
  if (!parsed) {
    return { ok: false, error: `no JSON output: ${(r.stdout + r.stderr).slice(0, 400)}`, wallMs };
  }
  return { ok: true, parsed, wallMs, stderr: r.stderr };
}

const selected = only ? APPS.filter((a) => only.has(a.name)) : APPS;
console.log(`Running ${selected.length} real-world messy apps (samples=${samples}, aot=${runAot}, pgo=${runPgo}, bun=${runBun})\n`);

const results = [];
let failures = 0;

for (const app of selected) {
  const bundlePath = join(WORK, `${app.name}.bundle.mjs`);
  const ibcPath = join(WORK, `${app.name}.ibc`);
  const aotPath = join(WORK, `${app.name}.aot`);

  try {
    if (app.nativeTsxPath) {
      // Bundle for Node/Bun using classic JSX so Node/Bun/ibex3c all run identical JSX lowering
      execFileSync('bun', ['build', app.nativeTsxPath, '--target=browser', '--format=esm', '--jsx-runtime=classic', '--outfile', bundlePath], { cwd: ROOT, stdio: 'pipe' });
    } else {
      const entryPath = join(WORK, `${app.name}.entry.mjs`);
      writeFileSync(entryPath, app.code);
      execFileSync('bun', ['build', entryPath, '--target=browser', '--format=esm', '--jsx-runtime=classic', '--define', 'process.env.NODE_ENV="production"', '--outfile', bundlePath], { cwd: CACHE, stdio: 'pipe' });
    }
  } catch (e) {
    failures++;
    console.log(`[FAIL] ${app.name.padEnd(22)} bundle error: ${(e.stderr?.toString() || e.message).slice(0, 300)}`);
    results.push({ name: app.name, ok: false, stage: 'bundle', error: e.message });
    continue;
  }

  // Reference run on Node
  const nodeRuns = [];
  let refCheck = null;
  let nodeErr = null;
  for (let s = 0; s < samples; s++) {
    const r = runTimed('node', [bundlePath], CACHE);
    if (!r.ok) { nodeErr = r.error; break; }
    nodeRuns.push(r.parsed.ms || r.wallMs);
    refCheck = r.parsed.check;
  }
  if (nodeErr) {
    failures++;
    console.log(`[FAIL] ${app.name.padEnd(22)} node error: ${nodeErr}`);
    results.push({ name: app.name, ok: false, stage: 'node', error: nodeErr });
    continue;
  }
  const nodeMs = median(nodeRuns);

  // Optional Bun run
  let bunMs = null;
  if (runBun) {
    const bunRuns = [];
    for (let s = 0; s < samples; s++) {
      const r = runTimed('bun', [bundlePath], CACHE);
      if (r.ok) bunRuns.push(r.parsed.ms || r.wallMs);
    }
    if (bunRuns.length) bunMs = median(bunRuns);
  }

  // Compile with ibex3c (native .tsx directly for react-tsx-native!)
  const compileTarget = app.nativeTsxPath || bundlePath;
  const compileCwd = app.nativeTsxPath ? ROOT : CACHE;
  const cRes = spawnSync(IBEX3C, [compileTarget, '-o', ibcPath], { cwd: compileCwd, encoding: 'utf8', timeout: 60000 });
  if (cRes.status !== 0) {
    failures++;
    const err = (cRes.stderr || cRes.stdout || `exit ${cRes.status}`).trim();
    console.log(`[FAIL] ${app.name.padEnd(22)} ibex3c compile error: ${err.slice(0, 400)}`);
    results.push({ name: app.name, ok: false, stage: 'compile', error: err });
    continue;
  }
  const ibcKb = Math.round(statSync(ibcPath).size / 1024);

  // Run on ibex3
  const ibexRuns = [];
  let ibexErr = null;
  let ibexCheck = null;
  let lastStats = {};
  let lastDetail = [];
  for (let s = 0; s < samples; s++) {
    const ibexArgs = s === samples - 1 ? ['--stats', '--stats-detail', ibcPath] : [ibcPath];
    const r = runTimed(IBEX3, ibexArgs, CACHE);
    if (!r.ok) { ibexErr = r.error; break; }
    ibexRuns.push(r.parsed.ms || r.wallMs);
    ibexCheck = r.parsed.check;
    if (s === samples - 1) {
      const st = parseStats(r.stderr);
      lastStats = st.stats;
      lastDetail = st.detailLines;
    }
  }
  if (ibexErr) {
    failures++;
    console.log(`[FAIL] ${app.name.padEnd(22)} ibex3 runtime error: ${ibexErr}`);
    results.push({ name: app.name, ok: false, stage: 'runtime', error: ibexErr });
    continue;
  }
  if (ibexCheck !== refCheck) {
    failures++;
    console.log(`[FAIL] ${app.name.padEnd(22)} OUTPUT MISMATCH!\n   node : ${refCheck}\n   ibex3: ${ibexCheck}`);
    results.push({ name: app.name, ok: false, stage: 'mismatch', refCheck, ibexCheck });
    continue;
  }

  const ibexMs = median(ibexRuns);
  const ratio = nodeMs > 0 ? (ibexMs / nodeMs).toFixed(2) + 'x' : '-';

  let aotMs = null;
  if (runAot) {
    const aComp = spawnSync(IBEX3C, [compileTarget, '-o', aotPath, '--aot', '--aot-select', 'auto', '--aot-text-budget-kb', '128'], { cwd: compileCwd, encoding: 'utf8', timeout: 90000 });
    if (aComp.status !== 0) {
      failures++;
      const err = (aComp.stderr || aComp.stdout || `exit ${aComp.status}`).trim().split('\n').slice(-4).join(' | ');
      console.log(`[FAIL] ${app.name.padEnd(22)} AOT compile error: ${err}`);
      results.push({ name: app.name, ok: false, stage: 'aot-compile', error: err });
      continue;
    }
    const aotRuns = [];
    let aotErr = null;
    let aotCheck = null;
    for (let s = 0; s < samples; s++) {
      const r = runTimed(aotPath, [], CACHE);
      if (!r.ok) { aotErr = r.error; break; }
      aotRuns.push(r.parsed.ms || r.wallMs);
      aotCheck = r.parsed.check;
    }
    if (aotErr) {
      failures++;
      console.log(`[FAIL] ${app.name.padEnd(22)} AOT runtime error: ${aotErr}`);
      results.push({ name: app.name, ok: false, stage: 'aot-runtime', error: aotErr });
      continue;
    }
    if (aotCheck !== refCheck) {
      failures++;
      console.log(`[FAIL] ${app.name.padEnd(22)} AOT OUTPUT MISMATCH!\n   node: ${refCheck}\n   aot : ${aotCheck}`);
      results.push({ name: app.name, ok: false, stage: 'aot-mismatch', refCheck, aotCheck });
      continue;
    }
    aotMs = median(aotRuns);
  }

  let pgoMs = null;
  if (runPgo) {
    const profPath = join(WORK, `${app.name}.folded`);
    const fbPath = join(WORK, `${app.name}.pgo`);
    const pgoPath = join(WORK, `${app.name}.pgo.aot`);
    const pRun = spawnSync(IBEX3, ['--fuel-profile', profPath, '--pgo-feedback', fbPath, ibcPath], { cwd: CACHE, encoding: 'utf8', timeout: 90000 });
    if (pRun.status !== 0 || !existsSync(profPath) || !existsSync(fbPath)) {
      failures++;
      const err = (pRun.stderr || pRun.stdout || `exit ${pRun.status}`).trim().split('\n').slice(-4).join(' | ');
      console.log(`[FAIL] ${app.name.padEnd(22)} PGO profile error: ${err}`);
      results.push({ name: app.name, ok: false, stage: 'pgo-profile', error: err });
      continue;
    }
    const pComp = spawnSync(IBEX3C, [compileTarget, '-o', pgoPath, '--aot', '--aot-select', profPath, '--aot-feedback', fbPath, '--aot-text-budget-kb', '128'], { cwd: compileCwd, encoding: 'utf8', timeout: 90000 });
    if (pComp.status !== 0) {
      failures++;
      const err = (pComp.stderr || pComp.stdout || `exit ${pComp.status}`).trim().split('\n').slice(-4).join(' | ');
      console.log(`[FAIL] ${app.name.padEnd(22)} PGO compile error: ${err}`);
      results.push({ name: app.name, ok: false, stage: 'pgo-compile', error: err });
      continue;
    }
    const pgoRuns = [];
    let pgoErr = null;
    let pgoCheck = null;
    for (let s = 0; s < samples; s++) {
      const r = runTimed(pgoPath, [], CACHE);
      if (!r.ok) { pgoErr = r.error; break; }
      pgoRuns.push(r.parsed.ms || r.wallMs);
      pgoCheck = r.parsed.check;
    }
    if (pgoErr) {
      failures++;
      console.log(`[FAIL] ${app.name.padEnd(22)} PGO runtime error: ${pgoErr}`);
      results.push({ name: app.name, ok: false, stage: 'pgo-runtime', error: pgoErr });
      continue;
    }
    if (pgoCheck !== refCheck) {
      failures++;
      console.log(`[FAIL] ${app.name.padEnd(22)} PGO OUTPUT MISMATCH!\n   node: ${refCheck}\n   pgo : ${pgoCheck}`);
      results.push({ name: app.name, ok: false, stage: 'pgo-mismatch', refCheck, pgoCheck });
      continue;
    }
    pgoMs = median(pgoRuns);
  }

  const gcStr = `gc=${lastStats.minor_gcs || 0}/${lastStats.major_gcs || 0}`;
  const slowStr = `slow[get=${lastStats.slow_get || 0} put=${lastStats.slow_put || 0} call=${lastStats.slow_call || 0} new=${lastStats.slow_construct || 0} add=${lastStats.slow_add || 0} gval=${lastStats.slow_get_val || 0} pval=${lastStats.slow_put_val || 0}]`;
  const bunStr = bunMs !== null ? `  bun=${bunMs.toFixed(1).padStart(6)}ms` : '';
  const aotStr = aotMs !== null ? `  aot=${aotMs.toFixed(1).padStart(6)}ms` : '';
  const pgoStr = pgoMs !== null ? `  pgo=${pgoMs.toFixed(1).padStart(6)}ms` : '';
  console.log(`[PASS] ${app.name.padEnd(22)} ibex3=${ibexMs.toFixed(1).padStart(6)}ms  node=${nodeMs.toFixed(1).padStart(6)}ms (${ratio.padStart(6)})${bunStr}${aotStr}${pgoStr}  ibc=${String(ibcKb).padStart(4)}K  ${gcStr}  ${slowStr}`);
  if (showDetail && lastDetail.length > 0) {
    for (const line of lastDetail) console.log(`       ${line}`);
  }

  results.push({ name: app.name, ok: true, ibexMs, nodeMs, bunMs, aotMs, pgoMs, ibcKb, check: ibexCheck, stats: lastStats });
}

console.log(`\n=== SUMMARY: ${selected.length - failures}/${selected.length} passed, ${failures} failed ===`);
if (jsonOut) {
  writeFileSync(jsonOut, JSON.stringify({ timestamp: new Date().toISOString(), results }, null, 2));
  console.log(`Wrote JSON report to ${jsonOut}`);
}
if (failures > 0) process.exit(1);
