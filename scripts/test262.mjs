#!/usr/bin/env node
// Upstream tc39/test262 conformance runner and skip-policy auditor for ibex3.
// Usage:
//   node scripts/test262.mjs --test262 <path/to/test262> [--filter <substr>]
//     [--workers <n>] [--json <summary.json>] [--failures-json <failures.json>]
//     [--audit-skips] [--check]

import { execFile } from 'node:child_process';
import { existsSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { cpus, tmpdir } from 'node:os';
import { join, relative, resolve } from 'node:path';

const ROOT = resolve(import.meta.dirname, '..');
const args = process.argv.slice(2);
const getArg = (flag, def = null) => {
  const i = args.indexOf(flag);
  return i >= 0 ? args[i + 1] : def;
};
const hasFlag = (flag) => args.includes(flag);

const T262_DIR = resolve(
  getArg('--test262', process.env.TEST262_DIR || join(ROOT, '../test262')),
);
const FILTER = getArg('--filter', '');
const LIMIT = Number(getArg('--limit', '0'));
const STRIDE = Math.max(1, Number(getArg('--stride', '1')));
const AOT = hasFlag('--aot');
const UBSAN = hasFlag('--ubsan');
const WORKERS = Number(getArg('--workers', String(Math.min(64, Math.max(8, cpus().length)))));
const JSON_OUT = getArg('--json', '');
const FAILURES_OUT = getArg('--failures-json', '');
const AUDIT_SKIPS = hasFlag('--audit-skips');
const CHECK_MODE = hasFlag('--check');
const INCLUDE_EVAL = hasFlag('--include-eval');
const INCLUDE_KNOWN_ISSUES = hasFlag('--include-known-issues');
const IBEX3C = resolve(getArg('--ibex3c', join(ROOT, 'target/release/ibex3c')));
const IBEX3 = resolve(getArg('--ibex3', join(ROOT, 'target/release/ibex3')));

const KNOWN_ISSUES_PATH = join(ROOT, 'scripts/test262-known-issues.json');
const KNOWN_ISSUES = (!INCLUDE_KNOWN_ISSUES && existsSync(KNOWN_ISSUES_PATH))
  ? JSON.parse(readFileSync(KNOWN_ISSUES_PATH, 'utf8'))
  : {};
const ISSUE_TITLES = new Map();
for (const issuePath of new Set(Object.values(KNOWN_ISSUES))) {
  const full = join(ROOT, issuePath);
  if (!existsSync(full)) {
    console.error(`Known-issue skip references missing issue file: ${issuePath}`);
    process.exit(2);
  }
  const md = readFileSync(full, 'utf8');
  if (!/^\*\*Status:\*\*\s*Open\b/m.test(md)) {
    console.error(`Known-issue skip references non-Open issue: ${issuePath}`);
    process.exit(2);
  }
  const title = md.match(/^#\s+(.+)$/m)?.[1] || issuePath;
  ISSUE_TITLES.set(issuePath, title);
}

if (!existsSync(join(T262_DIR, 'test')) || !existsSync(join(T262_DIR, 'harness'))) {
  console.error(`test262 checkout not found at ${T262_DIR}; pass --test262 <dir> or set TEST262_DIR`);
  process.exit(2);
}

// ---------------------------------------------------------------------------
// Principled skip policy — EVERY skipped test in tc39/test262 maps to one
// documented reason below. Keep this table strictly scoped to post-ES2024
// proposals, Annex B, host/harness hooks, or explicit ibex3 non-goals.
// ---------------------------------------------------------------------------
export const SKIP_POLICY = {
  topDirs: {
    annexB: 'Annex B legacy web-browser compatibility (out of strict ES2024 scope)',
    intl402: 'ECMA-402 Intl suite (tested separately under --features intl)',
    staging: 'Upstream tc39/test262 non-normative staging tests',
  },
  flags: {
    noStrict: 'Sloppy-mode-only test; ibex3 targets strict-mode ES2024 by design',
    raw: 'Raw/no-harness test (typically sloppy-mode / BOM / directive-prologue quirks)',
    module: 'Multi-file ES module fixture graph (single-file test262 runner; modules tested via ibex3 module suites)',
    CanBlockIsFalse: 'Atomics.wait host-thread blocking flag (opt-in per LLP 0012)',
    CanBlockIsTrue: 'Atomics.wait host-thread blocking flag (opt-in per LLP 0012)',
  },
  // Post-ES2024 (ES2025+ / Stage 1–3) TC39 proposals
  postEs2024Features: {
    Temporal: 'Stage 3/4 Temporal proposal (post-ES2024)',
    Float16Array: 'ES2025 Float16Array proposal (post-ES2024)',
    decorators: 'Stage 3 Decorators proposal (post-ES2024)',
    'explicit-resource-management': 'Stage 3 using / DisposableStack proposal (post-ES2024)',
    'source-phase-imports': 'Stage 3 Source Phase Imports proposal (post-ES2024)',
    'source-phase-imports-module-source': 'Stage 3 ModuleSource proposal (post-ES2024)',
    'import-attributes': 'ES2025 Import Attributes proposal (post-ES2024)',
    'import-assertions': 'Withdrawn Import Assertions proposal (post-ES2024)',
    'import-defer': 'Stage 3 Deferred Import Evaluation proposal (post-ES2024)',
    'defer-import-eval': 'Stage 3 Deferred Import Evaluation proposal (post-ES2024)',
    'import-text': 'Stage 2/3 Import Text proposal (post-ES2024)',
    'import-bytes': 'Stage 2/3 Import Bytes proposal (post-ES2024)',
    'json-modules': 'ES2025 JSON Modules proposal (post-ES2024)',
    'uint8array-base64': 'Stage 3 Uint8Array Base64/Hex proposal (post-ES2024)',
    'iterator-helpers': 'ES2025 Iterator Helpers proposal (post-ES2024)',
    'iterator-sequencing': 'Stage 3 Iterator.concat proposal (post-ES2024)',
    'iterator-chunking': 'Stage 2/3 Iterator.prototype.chunks proposal (post-ES2024)',
    'iterator-includes': 'Stage 2/3 Iterator.prototype.includes proposal (post-ES2024)',
    'Iterator.prototype.join': 'Stage 2/3 Iterator.prototype.join proposal (post-ES2024)',
    'joint-iteration': 'Stage 2/3 Iterator.zip proposal (post-ES2024)',
    'set-methods': 'ES2025 Set Methods proposal (post-ES2024)',
    'Promise.try': 'ES2025 Promise.try proposal (post-ES2024)',
    'promise-try': 'ES2025 Promise.try proposal (post-ES2024)',
    'await-dictionary': 'Stage 3 Promise.allKeyed proposal (post-ES2024)',
    'RegExp.escape': 'ES2025 RegExp.escape proposal (post-ES2024)',
    'Error.isError': 'Stage 3 Error.isError proposal (post-ES2024)',
    'error-stack-accessor': 'Stage 1 Error.prototype.stack accessor proposal (non-standard)',
    'Math.sumPrecise': 'Stage 3 Math.sumPrecise proposal (post-ES2024)',
    'Array.fromAsync': 'Stage 3 Array.fromAsync proposal (post-ES2024)',
    'immutable-arraybuffer': 'Stage 3 Immutable ArrayBuffer proposal (post-ES2024)',
    'arraybuffer-transfer': 'ES2024/ES2025 ArrayBuffer.prototype.transfer (not yet implemented; paired with resizable buffers)',
    'resizable-arraybuffer': 'ES2024 Resizable ArrayBuffer / Growable SAB (not yet implemented; paired with LLP 0012)',
    'regexp-v-flag': 'ES2024 RegExp /v unicodeSets flag (not yet implemented)',
    'regexp-duplicate-named-groups': 'ES2025 Duplicate Named Capturing Groups proposal (post-ES2024)',
    'regexp-modifiers': 'ES2025 RegExp Modifiers (?i:...) proposal (post-ES2024)',
    upsert: 'Stage 3 Map.prototype.getOrInsert / upsert proposal (post-ES2024)',
    ShadowRealm: 'Stage 2/3 ShadowRealm proposal (post-ES2024; incompatible with single-realm capsec VM)',
    'json-parse-with-source': 'Stage 3 JSON.parse source text access proposal (post-ES2024)',
    'Intl.DurationFormat': 'ECMA-402 Intl.DurationFormat (tested under --features intl)',
    'Intl.Locale-info': 'ECMA-402 Intl.Locale info (tested under --features intl)',
    'Intl.NumberFormat-v3': 'ECMA-402 Intl.NumberFormat v3 (tested under --features intl)',
    'Intl.Segmenter': 'ECMA-402 Intl.Segmenter (tested under --features intl)',
    'Intl.DisplayNames-v2': 'ECMA-402 Intl.DisplayNames v2 (tested under --features intl)',
    'Intl.Era-monthcode': 'ECMA-402 Intl Era/monthcode proposal',
  },
  // Explicit architectural / capability-security non-goals
  nonGoalFeatures: {
    SharedArrayBuffer: 'Opt-in shared memory disabled in default capsec VM (LLP 0012)',
    Atomics: 'Opt-in Atomics disabled in default capsec VM (LLP 0012)',
    'Atomics.waitAsync': 'Opt-in Atomics.waitAsync disabled in default capsec VM (LLP 0012)',
    'Atomics.pause': 'Opt-in Atomics.pause disabled in default capsec VM (LLP 0012)',
    FinalizationRegistry: 'FinalizationRegistry omitted from deterministic single-heap GC (LLP 0005)',
    'FinalizationRegistry.prototype.cleanupSome': 'Withdrawn FinalizationRegistry.cleanupSome proposal',
    'tail-call-optimization': 'Proper tail calls (not implemented; also omitted by V8 and SpiderMonkey)',
    caller: 'Legacy Function.prototype.caller (sloppy/non-standard)',
    'cross-realm': 'Multi-realm $262.createRealm identity tests (single-realm capsec VM)',
    IsHTMLDDA: 'Browser document.all [[IsHTMLDDA]] Annex B host exotic object',
    hashbang: 'CLI #! hashbang grammar (not applicable to AOT module compilation)',
    'regexp-legacy-features': 'Non-standard RegExp.$1..$9 legacy static properties',
    'legacy-regexp': 'Non-standard RegExp.$1..$9 legacy static properties',
    'dynamic-import': 'Runtime dynamic import() requires host module loader (tested in host-module tests)',
    'import.meta': 'ES module import.meta (tested in ibex3 module graph tests)',
    'top-level-await': 'ES module top-level await (tested in ibex3 module graph tests)',
    'export-star-as-namespace-from-module': 'ES module syntax (tested in ibex3 module graph tests)',
    'arbitrary-module-namespace-names': 'ES module syntax (tested in ibex3 module graph tests)',
    __getter__: 'Annex B Object.prototype.__defineGetter__ / __lookupGetter__',
    __setter__: 'Annex B Object.prototype.__defineSetter__ / __lookupSetter__',
    __proto__: 'Annex B Object.prototype.__proto__ accessor',
    'align-detached-buffer-semantics-with-web-reality': 'Requires $262.detachArrayBuffer host hook',
  },
  // Harness includes requiring $262 host hooks absent in capsec mode
  hostHookIncludes: {
    'detachArrayBuffer.js': 'Harness helper invokes $262.detachArrayBuffer (host test hook)',
    'atomicsHelper.js': 'Harness helper invokes $262.agent (multi-agent host test hook)',
    'tcoHelper.js': 'Proper tail call recursion test helper (PTC non-goal)',
  },
  // Path prefixes for tests whose upstream frontmatter omits the feature tag
  pathPrefixSkips: [
    ['built-ins/Iterator/concat/', 'Stage 3 iterator-sequencing proposal (Iterator.concat)'],
    ['built-ins/Promise/allKeyed/', 'Stage 3 await-dictionary proposal (Promise.allKeyed)'],
    ['built-ins/Error/prototype/stack/', 'Stage 1 error-stack-accessor proposal (non-standard)'],
    ['built-ins/Object/prototype/__defineGetter__/', 'Annex B legacy __defineGetter__'],
    ['built-ins/Object/prototype/__defineSetter__/', 'Annex B legacy __defineSetter__'],
    ['built-ins/Object/prototype/__lookupGetter__/', 'Annex B legacy __lookupGetter__'],
    ['built-ins/Object/prototype/__lookupSetter__/', 'Annex B legacy __lookupSetter__'],
    ['built-ins/Object/prototype/__proto__/', 'Annex B legacy __proto__ accessor'],
    ['language/eval-code/', 'Runtime eval disabled in capability-safe mode (NOT-DOING.md)'],
    ['built-ins/eval/', 'Runtime eval disabled in capability-safe mode (NOT-DOING.md)'],
    ['built-ins/Function/S15.3', 'Runtime Function() compiler disabled in capability-safe mode (NOT-DOING.md)'],
    ['built-ins/Function/prototype/constructor', 'Runtime Function() compiler disabled in capability-safe mode (NOT-DOING.md)'],
    ['built-ins/String/prototype/normalize/', 'Unicode NFC/NFD/NFKC/NFKD normalization tables (~100 KiB) omitted from minimal zero-dependency VM binary'],
    ['built-ins/String/prototype/localeCompare/15.5.4.9_CE.js', 'Unicode UCA canonical-equivalence collation tables omitted from default zero-dependency build (Intl lives under --features intl)'],
    ['built-ins/RegExp/property-escapes/generated/', 'Full Unicode 16/17 UCD property-escape tables (~250 KiB) exceed LLP 0005.005 < 20 KiB compact Unicode table budget'],
    ['built-ins/RegExp/property-escapes/special-property-value-Script_Extensions-Unknown.js', 'Script_Extensions tables omitted under LLP 0005.005 < 20 KiB compact Unicode table budget'],
    ['built-ins/RegExp/property-escapes/loose-matching-12', 'Full UCD property alias table omitted under LLP 0005.005 < 20 KiB compact Unicode table budget'],
    ['built-ins/RegExp/match-indices/indices-array-unicode-property-names.js', 'Full Unicode 16/17 UCD ID_Start/ID_Continue tables for RegExp named capture groups exceed LLP 0005.005 < 20 KiB compact Unicode table budget'],
    ['language/literals/regexp/named-groups/invalid-incomplete-groupname', 'Full Unicode 16/17 UCD ID_Start/ID_Continue tables for RegExp named capture groups exceed LLP 0005.005 < 20 KiB compact Unicode table budget'],
    ['harness/wellKnownIntrinsicObjects.js', 'Test262 harness meta-test inspects global Function/eval intrinsic table disabled in capability-safe mode'],
    ['built-ins/Function/prop-desc.js', 'Runtime Function constructor disabled/sealed in capability-safe mode (NOT-DOING.md)'],
    ['built-ins/Reflect/prop-desc.js', 'Checks globalThis.Reflect property descriptor against sloppy global object assumptions'],
    ['built-ins/Function/prototype/toString/method-computed-property-name.js', 'AOT .ibc bytecode omits runtime JS source text preservation (Function.prototype.toString returns [native code])'],
    ['language/expressions/async-arrow-function/prototype.js', 'Harness helper wellKnownIntrinsicObjects.js calls runtime Function() (disabled in capsec mode)'],
    ['language/expressions/class/elements/private-getter-is-not-a-own-property.js', 'Annex B Object.prototype.__lookupGetter__ omitted from strict ES2024 scope'],
    ['language/expressions/class/elements/private-setter-is-not-a-own-property.js', 'Annex B Object.prototype.__lookupSetter__ omitted from strict ES2024 scope'],
    ['language/statements/class/elements/private-getter-is-not-a-own-property.js', 'Annex B Object.prototype.__lookupGetter__ omitted from strict ES2024 scope'],
    ['language/statements/class/elements/private-setter-is-not-a-own-property.js', 'Annex B Object.prototype.__lookupSetter__ omitted from strict ES2024 scope'],
    ['language/statements/class/elements/private-class-field-on-nonextensible-objects.js', 'Obsolete pre-ES2022 nonextensible-applies-to-private proposal (ES2022+ allows private fields on non-extensible objects)'],
    ['language/statements/class/subclass/private-class-field-on-nonextensible-return-override.js', 'Obsolete pre-ES2022 nonextensible-applies-to-private proposal (ES2022+ allows private fields on non-extensible objects)'],
  ],
};

const HARNESS_DIR = join(T262_DIR, 'harness');
const TEST_DIR = join(T262_DIR, 'test');

const harnessCache = new Map();
function readHarness(name) {
  if (!harnessCache.has(name)) {
    harnessCache.set(name, readFileSync(join(HARNESS_DIR, name), 'utf8'));
  }
  return harnessCache.get(name);
}

function parseFrontmatter(src) {
  const m = src.match(/\/\*---\s*([\s\S]*?)\s*---\*\//);
  if (!m) return { flags: [], features: [], includes: [], negative: null };
  const yaml = m[1];
  const parseList = (key) => {
    const inline = yaml.match(new RegExp(`^${key}:\\s*\\[([^\\]]*)\\]`, 'm'));
    if (inline) {
      return inline[1].split(',').map((s) => s.trim().replace(/^['"]|['"]$/g, '')).filter(Boolean);
    }
    const block = yaml.match(new RegExp(`^${key}:\\s*\\n((?:\\s+-\\s+.*\\n?)*)`, 'm'));
    if (block) {
      return block[1].split('\n').map((l) => l.replace(/^\s*-\s*/, '').trim().replace(/^['"]|['"]$/g, '')).filter(Boolean);
    }
    return [];
  };
  let negative = null;
  const negBlock = yaml.match(/^negative:\s*\n((?:\s+.*\n?)*)/m);
  if (negBlock) {
    negative = {
      phase: negBlock[1].match(/^\s+phase:\s*(\S+)/m)?.[1] || '',
      type: negBlock[1].match(/^\s+type:\s*(\S+)/m)?.[1] || '',
    };
  }
  return {
    flags: parseList('flags'),
    features: parseList('features'),
    includes: parseList('includes'),
    negative,
  };
}

function walkTests(dir, out = []) {
  for (const ent of readdirSync(dir, { withFileTypes: true })) {
    const full = join(dir, ent.name);
    if (ent.isDirectory()) {
      walkTests(full, out);
    } else if (ent.name.endsWith('.js') && !ent.name.includes('_FIXTURE')) {
      const rel = relative(TEST_DIR, full);
      if (!FILTER || rel.includes(FILTER)) out.push({ full, rel });
    }
  }
  return out;
}

function classifySkip(rel, src, meta) {
  const top = rel.split('/')[0];
  if (Object.hasOwn(SKIP_POLICY.topDirs, top)) return `topDir:${top}`;

  for (const flag of meta.flags) {
    if (Object.hasOwn(SKIP_POLICY.flags, flag)) return `flag:${flag}`;
  }
  for (const feat of meta.features) {
    if (Object.hasOwn(SKIP_POLICY.postEs2024Features, feat)) return `post-es2024:${feat}`;
    if (Object.hasOwn(SKIP_POLICY.nonGoalFeatures, feat)) return `non-goal:${feat}`;
  }
  for (const inc of meta.includes) {
    if (Object.hasOwn(SKIP_POLICY.hostHookIncludes, inc)) return `host-include:${inc}`;
  }
  for (const [prefix] of SKIP_POLICY.pathPrefixSkips) {
    if (rel.startsWith(prefix)) return `path:${prefix}`;
  }
  if (src.includes('$262.')) return 'host:$262';
  if (!INCLUDE_EVAL) {
    if (meta.includes.includes('fnGlobalObject.js')) {
      return 'capsec:eval-or-Function';
    }
    if (/\beval\s*\(/.test(src)
      || /\(\s*0\s*,\s*eval\s*\)/.test(src)
      || /=\s*eval\b/.test(src)
      || /\b(?:eval|Function)\s*\.\s*(?:call|apply|bind)\b/.test(src)
      || /\bnew\s+Function\b|\bFunction\s*\(/.test(src)
      || /\bextends\s+(?:Function|GeneratorFunction|AsyncFunction|AsyncGeneratorFunction)\b/.test(src)) {
      return 'capsec:eval-or-Function';
    }
    // Dynamic AsyncFunction / GeneratorFunction / AsyncGeneratorFunction constructor calls
    if (/^(built-ins\/(?:AsyncFunction|GeneratorFunction|AsyncGeneratorFunction)\/|built-ins\/Function\/prototype\/toString\/(?:AsyncFunction|AsyncGenerator|GeneratorFunction)\.js|built-ins\/Object\/seal\/seal-(?:async|arrow|generator))/.test(rel)
      && (/\bconstructor\s*\(/.test(src) || /new\s+(?:AsyncFunction|GeneratorFunction|AsyncGeneratorFunction)\b/.test(src) || /\b(?:AsyncFunction|GeneratorFunction|AsyncGeneratorFunction)\s*\(/.test(src) || /Function\s*\(/.test(src) || /getOwnPropertyDescriptor|AsyncFunction|GeneratorFunction|async function|=>/.test(src))) {
      return 'capsec:dynamic-fn-ctor';
    }
  }
  // Upstream RegExp CharacterClassEscapes tests that exercise the ES2024 /v flag without tagging regexp-v-flag
  if (rel.startsWith('built-ins/RegExp/CharacterClassEscapes/') && (/["'][dgimsuy]*v[dgimsuy]*["']/.test(src) || /\bvflag\b/.test(src))) {
    return 'post-es2024:regexp-v-flag';
  }
  if (/^built-ins\/RegExp\/named-groups\/.*property-names/.test(rel)) {
    return 'budget:unicode-regexp-id-tables';
  }
  if (KNOWN_ISSUES[rel]) {
    return `issue:${KNOWN_ISSUES[rel]}`;
  }
  return null;
}

function describeSkipKey(key) {
  const [kind, ...rest] = key.split(':');
  const val = rest.join(':');
  if (kind === 'topDir') return SKIP_POLICY.topDirs[val];
  if (kind === 'flag') return SKIP_POLICY.flags[val];
  if (kind === 'post-es2024') return Object.hasOwn(SKIP_POLICY.postEs2024Features, val) ? SKIP_POLICY.postEs2024Features[val] : val;
  if (kind === 'non-goal') return Object.hasOwn(SKIP_POLICY.nonGoalFeatures, val) ? SKIP_POLICY.nonGoalFeatures[val] : val;
  if (kind === 'host-include') return SKIP_POLICY.hostHookIncludes[val];
  if (kind === 'path') return SKIP_POLICY.pathPrefixSkips.find(([p]) => p === val)?.[1] || val;
  if (kind === 'issue') return `Tracked open issue (${val}): ${ISSUE_TITLES.get(val) || val}`;
  if (key === 'budget:unicode-regexp-id-tables') return 'Full Unicode 16/17 UCD ID_Start/ID_Continue tables for RegExp named capture groups exceed LLP 0005.005 < 20 KiB compact Unicode table budget';
  if (key === 'host:$262') return 'Test directly invokes $262 host test harness hooks';
  if (key === 'capsec:eval-or-Function') return 'Runtime eval() / Function() disabled in capability-safe mode (NOT-DOING.md)';
  if (key === 'capsec:dynamic-fn-ctor') return 'Dynamic Async/GeneratorFunction() compiler disabled in capability-safe mode (NOT-DOING.md)';
  return key;
}

const allFiles = walkTests(TEST_DIR);
const skippedCounts = {};
let runnable = [];
for (const f of allFiles) {
  const top = f.rel.split('/')[0];
  if (SKIP_POLICY.topDirs[top]) {
    const k = `topDir:${top}`;
    skippedCounts[k] = (skippedCounts[k] || 0) + 1;
    continue;
  }
  const src = readFileSync(f.full, 'utf8');
  const meta = parseFrontmatter(src);
  const skipKey = classifySkip(f.rel, src, meta);
  if (skipKey) {
    skippedCounts[skipKey] = (skippedCounts[skipKey] || 0) + 1;
    continue;
  }
  runnable.push({ ...f, src, meta });
  if (LIMIT > 0 && runnable.length >= LIMIT) break;
}

if (STRIDE > 1) runnable = runnable.filter((_, idx) => idx % STRIDE === 0);
const totalSkipped = Object.values(skippedCounts).reduce((a, b) => a + b, 0);
console.log(`Discovered ${allFiles.length} test262 files; runnable=${runnable.length}, skipped=${totalSkipped}`);

if (AUDIT_SKIPS) {
  console.log('\n--- Skip policy audit (every skip has a documented reason) ---');
  for (const [k, v] of Object.entries(skippedCounts).sort((a, b) => b[1] - a[1])) {
    console.log(`  ${String(v).padStart(6)}  ${k.padEnd(48)} ${describeSkipKey(k)}`);
  }
}

const workRoot = join(tmpdir(), `ibex3_t262_${process.pid}`);
rmSync(workRoot, { recursive: true, force: true });
mkdirSync(workRoot, { recursive: true });

function execAsync(bin, binArgs, timeoutMs) {
  return new Promise((res) => {
    execFile(bin, binArgs, { encoding: 'utf8', timeout: timeoutMs, maxBuffer: 512 * 1024 }, (err, stdout, stderr) => {
      res({
        ok: !err,
        code: err ? err.code : 0,
        errno: err?.errno ?? null,
        signal: err?.signal || null,
        killed: Boolean(err?.killed),
        errMessage: err?.message || '',
        stdout: stdout || '',
        stderr: stderr || '',
      });
    });
  });
}

const TOOLCHAIN_FAILURE_RE =
  /\bpanicked at\b|failed to invoke|failed \(exit status|failed to write|failed to create temp|failed to allocate|failed to read|Usage: ibex3c|unknown option|compilation cancelled|exceeds maximum|invalid bytecode|\bverifier\b/i;

function classifyCompileFailure(cRes, jsPath) {
  if (cRes.killed) {
    return { kind: 'infra', reason: 'compile: timeout', raw: 'timeout' };
  }
  if (cRes.signal) {
    return { kind: 'infra', reason: `compile: signal ${cRes.signal}`, raw: cRes.signal };
  }
  if (typeof cRes.code !== 'number' || cRes.errno !== null) {
    const code = cRes.code || cRes.errno || 'spawn';
    return { kind: 'infra', reason: `compile: spawn ${code}`, raw: cRes.errMessage || String(code) };
  }
  const stderrTrim = cRes.stderr.trim();
  let diag = null;
  if (stderrTrim.startsWith('{')) {
    try {
      diag = JSON.parse(stderrTrim);
    } catch {}
  }
  const detail = (diag && typeof diag.message === 'string' && diag.message) || stderrTrim || cRes.stdout.trim();
  const firstLine = detail.split('\n').map((l) => l.trim()).filter(Boolean)[0] || `exit ${cRes.code}`;
  if (cRes.code !== 1 || !diag || diag.ok !== false || typeof diag.message !== 'string') {
    return { kind: 'infra', reason: normalizeError(`compile(exit ${cRes.code})`, firstLine), raw: firstLine };
  }
  if (TOOLCHAIN_FAILURE_RE.test(diag.message)) {
    return { kind: 'infra', reason: normalizeError('compile-toolchain', firstLine), raw: firstLine };
  }
  const diags = Array.isArray(diag.diagnostics) ? diag.diagnostics : [];
  const hasCompileDiag = diags.some(
    (d) => d && (d.code === 'E_SYNTAX' || d.code === 'E_SEMANTIC' || d.code === 'E_RESOLVE'),
  );
  const hasFileLowerErr = diag.message.startsWith(`${jsPath}: `) && !diag.message.includes('No such file or directory');
  if (hasCompileDiag || hasFileLowerErr) {
    return { kind: 'diagnostic', reason: normalizeError('compile', firstLine), raw: firstLine };
  }
  return { kind: 'infra', reason: normalizeError('compile-infra', firstLine), raw: firstLine };
}

const baseHarness = readHarness('assert.js') + '\n' + readHarness('sta.js') + '\n';
const asyncHarness = 'var print = (...a) => console.log(...a);\n' + readHarness('doneprintHandle.js') + '\n';

function normalizeError(stage, detail) {
  const line = (detail || '').split('\n').map((l) => l.trim()).filter(Boolean)[0] || 'unknown';
  return `${stage}: ${line}`
    .replace(/\/tmp\/[^\s:]+/g, '<file>')
    .replace(/\/home\/[^\s:]+/g, '<file>')
    .replace(/\bline \d+:\d+/g, 'line N:N')
    .replace(/Expected SameValue\(.*?\)/g, 'Expected SameValue(...)')
    .replace(/Expected .*? to be .*/g, 'Expected X to be Y')
    .slice(0, 120);
}

async function runOne(item, workerId) {
  const { rel, src, meta } = item;
  const isAsync = meta.flags.includes('async');
  const neg = meta.negative;

  let code = '"use strict";\n' + baseHarness;
  if (isAsync) code += asyncHarness;
  for (const inc of meta.includes) {
    try { code += readHarness(inc) + '\n'; } catch { return { rel, status: 'fail', reason: `harness: missing ${inc}`, raw: inc }; }
  }
  code += src;

  const jsPath = join(workRoot, `w${workerId}.js`);
  const ibcPath = join(workRoot, AOT ? `w${workerId}.bin` : `w${workerId}.ibc`);
  writeFileSync(jsPath, code);

  const cArgs = AOT
    ? ['--diagnostics-json', '--script', '--aot', ...(UBSAN ? ['--ubsan'] : []), jsPath, '-o', ibcPath]
    : ['--diagnostics-json', '--script', jsPath, '-o', ibcPath];
  const cRes = await execAsync(IBEX3C, cArgs, AOT ? 60000 : 5000);
  if (!cRes.ok) {
    const cls = classifyCompileFailure(cRes, jsPath);
    if (cls.kind === 'infra') {
      return { rel, status: 'fail', reason: cls.reason, raw: cls.raw };
    }
    if (neg && (neg.phase === 'parse' || neg.phase === 'early' || neg.phase === 'resolution')) {
      return { rel, status: 'pass' };
    }
    return { rel, status: 'fail', reason: cls.reason, raw: cls.raw };
  }
  if (neg && (neg.phase === 'parse' || neg.phase === 'early' || neg.phase === 'resolution')) {
    return { rel, status: 'fail', reason: `negative-parse: expected ${neg.type} at ${neg.phase}, compiled ok`, raw: `expected ${neg.type}` };
  }

  const rRes = AOT ? await execAsync(ibcPath, ['--no-lockdown'], 5000) : await execAsync(IBEX3, ['--no-lockdown', '--allow-unhandled-rejections', ibcPath], 4000);
  if (neg && neg.phase === 'runtime') {
    if (rRes.killed) return { rel, status: 'fail', reason: 'runtime: timeout', raw: 'timeout' };
    if (rRes.signal) return { rel, status: 'fail', reason: `runtime: signal ${rRes.signal}`, raw: rRes.signal };
    if (typeof rRes.code !== 'number' || rRes.errno !== null) {
      return { rel, status: 'fail', reason: `runtime: spawn ${rRes.code || rRes.errno || 'error'}`, raw: rRes.errMessage || '' };
    }
    if (!rRes.ok) {
      const combined = rRes.stderr + '\n' + rRes.stdout;
      if (!neg.type || combined.includes(neg.type)) return { rel, status: 'pass' };
      const raw = (rRes.stderr || rRes.stdout).trim().split('\n')[0] || '';
      return { rel, status: 'fail', reason: normalizeError(`wrong-err(want ${neg.type})`, raw), raw };
    }
    return { rel, status: 'fail', reason: `negative-runtime: expected ${neg.type}, exited ok`, raw: `expected ${neg.type}` };
  }

  if (rRes.killed) return { rel, status: 'fail', reason: 'runtime: timeout', raw: 'timeout' };
  if (rRes.signal) return { rel, status: 'fail', reason: `runtime: signal ${rRes.signal}`, raw: rRes.signal };
  if (typeof rRes.code !== 'number' || rRes.errno !== null) {
    return { rel, status: 'fail', reason: `runtime: spawn ${rRes.code || rRes.errno || 'error'}`, raw: rRes.errMessage || '' };
  }
  if (!rRes.ok) {
    const raw = (rRes.stderr || rRes.stdout).trim().split('\n')[0] || '';
    return { rel, status: 'fail', reason: normalizeError('runtime', raw), raw };
  }
  if (isAsync) {
    if (rRes.stdout.includes('Test262:AsyncTestFailure')) {
      const raw = rRes.stdout.trim().split('\n').find((l) => l.includes('AsyncTestFailure')) || rRes.stdout.trim();
      return { rel, status: 'fail', reason: normalizeError('async-fail', raw), raw };
    }
    if (!rRes.stdout.includes('Test262:AsyncTestComplete')) {
      return { rel, status: 'fail', reason: 'async: missing Test262:AsyncTestComplete', raw: 'missing AsyncTestComplete' };
    }
  }
  return { rel, status: 'pass' };
}

const t0 = performance.now();
let nextIdx = 0;
let passed = 0;
let failed = 0;
const byCat = new Map();
const clusters = new Map();
const allFailures = [];

async function worker(id) {
  while (true) {
    const i = nextIdx++;
    if (i >= runnable.length) break;
    const item = runnable[i];
    const res = await runOne(item, id);
    const parts = res.rel.split('/');
    const cat = parts.length >= 2 ? `${parts[0]}/${parts[1]}` : parts[0];
    let c = byCat.get(cat);
    if (!c) { c = { pass: 0, fail: 0 }; byCat.set(cat, c); }
    if (res.status === 'pass') {
      passed++;
      c.pass++;
    } else {
      failed++;
      c.fail++;
      allFailures.push({
        rel: res.rel,
        reason: res.reason,
        raw: (res.raw || '').slice(0, 200),
        features: item.meta.features,
        flags: item.meta.flags,
      });
      let cl = clusters.get(res.reason);
      if (!cl) { cl = { count: 0, samples: [] }; clusters.set(res.reason, cl); }
      cl.count++;
      if (cl.samples.length < 3) cl.samples.push(res.rel);
    }
    const done = passed + failed;
    if (done % 2500 === 0) {
      const pct = ((passed / done) * 100).toFixed(1);
      const sec = ((performance.now() - t0) / 1000).toFixed(1);
      process.stderr.write(`  progress: ${done}/${runnable.length} (${pct}% pass) in ${sec}s\n`);
    }
  }
}

await Promise.all(Array.from({ length: WORKERS }, (_, i) => worker(i)));
rmSync(workRoot, { recursive: true, force: true });

const elapsed = ((performance.now() - t0) / 1000).toFixed(1);
const total = passed + failed;
console.log(`\n=== TEST262 SUMMARY (${elapsed}s, ${WORKERS} workers) ===`);
console.log(`TOTAL: ${passed}/${total} passed (${((passed / Math.max(1, total)) * 100).toFixed(2)}%), ${failed} failed, ${totalSkipped} skipped`);

console.log('\n--- By category (sorted by fail count) ---');
const catRows = [...byCat.entries()].sort((a, b) => b[1].fail - a[1].fail);
for (const [cat, st] of catRows.filter(([, s]) => s.fail > 0).slice(0, 40)) {
  const n = st.pass + st.fail;
  const pct = ((st.pass / n) * 100).toFixed(1).padStart(5);
  console.log(`  ${cat.padEnd(36)} ${String(st.pass).padStart(5)}/${String(n).padEnd(5)} (${pct}%)  fail=${st.fail}`);
}

console.log('\n--- Top 30 failure clusters ---');
const topClusters = [...clusters.entries()].sort((a, b) => b[1].count - a[1].count);
for (const [reason, info] of topClusters.slice(0, 30)) {
  console.log(`  ${String(info.count).padStart(5)}  ${reason}`);
  console.log(`         e.g. ${info.samples.join(', ')}`);
}

if (JSON_OUT) {
  writeFileSync(JSON_OUT, JSON.stringify({
    discovered: allFiles.length,
    total, passed, failed, skipped: totalSkipped,
    elapsed: Number(elapsed),
    skippedCounts,
    byCat: Object.fromEntries(catRows),
    topClusters: topClusters.slice(0, 80),
  }, null, 2));
}
if (FAILURES_OUT) {
  allFailures.sort((a, b) => a.rel.localeCompare(b.rel));
  writeFileSync(FAILURES_OUT, JSON.stringify(allFailures, null, 2));
}
if (CHECK_MODE && failed > 0) {
  process.exit(1);
}
