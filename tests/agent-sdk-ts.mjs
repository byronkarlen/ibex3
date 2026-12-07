#!/usr/bin/env node
// End-to-end Node/TS SDK suite for ibex3-agent (LLP 0017.000 - 0017.003)
// plus the Zero-Diagnostic Pre-Flight Oracle over tests/{conformance,test262-core,real-libs}.mjs.

import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { chmodSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import vm from 'node:vm';
import { EffectLedgerRecorder, IbexAgentClient, WorkerError } from '../sdk/ts/ibex3_agent.mjs';

const ROOT = resolve(import.meta.dirname, '..');
const BIN = process.env.IBEX3_AGENT_BIN || join(ROOT, 'target/release/ibex3-agent');
const SANDBOX_OS =
  process.platform === 'linux' && (process.arch === 'x64' || process.arch === 'arm64')
    ? 'strict'
    : 'auto';

async function testTsSdkE2e() {
  const midturnPayloads = [];
  let price = 42;
  const buys = [];
  let stepCalls = 0;

  const clientA = new IbexAgentClient({
    binary: BIN,
    sandboxOs: SANDBOX_OS,
    webCore: 'all',
  });
  try {
    await clientA.initTools([
      {
        name: 'store.upload',
        description: 'upload artifact',
        effect: 'effect',
        inputSchema: {
          type: 'object',
          properties: { blob: { 'x-ibex-artifact': true } },
          required: ['blob'],
        },
        handler: async (_args, ctx) => {
          const got = await clientA.artifactGet(ctx.artifacts[0].artifactId);
          midturnPayloads.push(new TextDecoder().decode(got.bytes));
          return { byteLen: got.bytes.length };
        },
      },
      {
        name: 'market.price',
        description: 'live price',
        effect: 'read',
        inputSchema: { type: 'object', properties: {} },
        handler: () => price,
      },
      {
        name: 'market.buy',
        description: 'buy',
        effect: 'effect',
        inputSchema: {
          type: 'object',
          properties: { amount: { type: 'number' } },
          required: ['amount'],
        },
        handler: (a) => {
          buys.push(a.amount);
          return { bought: a.amount };
        },
      },
      {
        name: 'flaky.step',
        description: 'step',
        effect: 'effect',
        inputSchema: {
          type: 'object',
          properties: { step: { type: 'number' } },
          required: ['step'],
        },
        handler: (a) => {
          stepCalls++;
          if (a.step === 2 && stepCalls === 2) throw new Error('boom step 2');
          return { step: a.step, callNo: stepCalls };
        },
      },
    ]);

    // 1. Mid-turn artifactGet
    const rMid = await clientA.run(`
      const a = artifacts.fromText("ts-midturn-hello", "text/plain", "hi.txt");
      return await tools.store.upload({ blob: a });
    `);
    assert.equal(rMid.ok, true);
    assert.deepEqual(midturnPayloads, ['ts-midturn-hello']);

    // 2. plan() with live Read -> commitPlan() divergence & success
    const p1 = await clientA.plan(`
      const p = await tools.market.price({});
      return await tools.market.buy({ amount: p });
    `);
    assert.equal(p1.ok, true);
    assert.ok(p1.planId);
    assert.equal(buys.length, 0);

    price = 999;
    const div = await clientA.commitPlan(p1.planId);
    assert.equal(div.ok, false);
    assert.equal(div.exitCode, 6);
    assert.equal(buys.length, 0);

    const p2 = await clientA.plan(`
      const p = await tools.market.price({});
      return await tools.market.buy({ amount: p });
    `);
    assert.equal(p2.ok, true);
    const committed = await clientA.commitPlan(p2.planId);
    assert.equal(committed.ok, true);
    assert.deepEqual(buys, [999]);

    // 3. autoCheckpoint + failed run effectLedger + resume + EffectLedgerRecorder
    const rec = new EffectLedgerRecorder();
    const failRun = await clientA.run(
      `
      const s1 = await tools.flaky.step({ step: 1 });
      const s2 = await tools.flaky.step({ step: 2 });
      return { a: s1, b: s2 };
      `,
      { autoCheckpoint: true, ledgerRecorder: rec },
    );
    assert.equal(failRun.ok, false);
    assert.ok(failRun.preTurnCheckpointId);
    assert.ok(failRun.effectLedger);
    assert.equal(stepCalls, 2);

    const resRun = await clientA.run(
      `
      const s1 = await tools.flaky.step({ step: 1 });
      const s2 = await tools.flaky.step({ step: 2 });
      return { a: s1, b: s2 };
      `,
      {
        resume: {
          fromCheckpoint: failRun.preTurnCheckpointId,
          ledger: failRun.effectLedger,
          divergencePolicy: 'failOnOrphanedCommitted',
        },
      },
    );
    assert.equal(resRun.ok, true);
    assert.equal(stepCalls, 3);
    assert.equal(resRun.result.a.callNo, 1);
    assert.equal(resRun.result.b.callNo, 3);

    // 4. resultSchema + rollbackOnInvalidResult
    const badSchema = await clientA.run(
      `const ghostVar = 42; return { ok: 123 };`,
      {
        resultSchema: {
          type: 'object',
          properties: { ok: { type: 'boolean' } },
          required: ['ok'],
        },
        rollbackOnInvalidResult: true,
      },
    );
    assert.equal(badSchema.ok, false);
    assert.equal(badSchema.error.kind, 'result_schema_invalid');

    // 5. Cross-worker exportCheckpoint -> importCheckpoint with reversed tools & chunking
    await clientA.run(`
      const bigStr = "Z".repeat(160_000);
      const savedArt = artifacts.fromText("ts-persisted-blob", "text/plain", "ts.txt");
      return bigStr.length;
    `);
    const ckptId = await clientA.checkpoint();
    const exp = await clientA.exportCheckpoint(ckptId, { chunkBytes: 32768 });
    assert.equal(new TextDecoder().decode(exp.bytes.subarray(0, 4)), 'IBXC');
    assert.equal(exp.sha256, createHash('sha256').update(exp.bytes).digest('hex'));

    const blobs = [];
    for (const entry of exp.artifactManifest) {
      assert.ok(entry.artifactId, 'manifest entry must carry live artifactId');
      blobs.push(await clientA.artifactGet(entry.artifactId));
    }

    const clientB = new IbexAgentClient({ binary: BIN, sandboxOs: SANDBOX_OS, webCore: 'all' });
    try {
      await clientB.initTools([
        { name: 'flaky.step', description: 'step', effect: 'effect', inputSchema: { type: 'object' }, handler: () => ({}) },
        { name: 'market.buy', description: 'buy', effect: 'effect', inputSchema: { type: 'object' }, handler: () => ({}) },
        { name: 'market.price', description: 'price', effect: 'read', inputSchema: { type: 'object' }, handler: () => 1234 },
        { name: 'store.upload', description: 'upload', effect: 'effect', inputSchema: { type: 'object' }, handler: () => ({}) },
      ]);
      const bindings = [];
      for (const got of blobs) {
        const put = await clientB.artifactPut(got.bytes, {
          mediaType: got.mediaType,
          label: got.label ?? undefined,
          taintMaskHex: got.taintMaskHex,
          guestReadable: got.guestReadable,
        });
        bindings.push({ artifactId: put.artifactId });
      }
      const imp = await clientB.importCheckpoint(exp.bytes, {
        artifactBindings: bindings,
        minTaintMaskHex: exp.taintMaskHex,
        minTurnEpoch: exp.turnEpoch,
        activate: true,
        chunkBytes: 32768,
      });
      assert.equal(imp.activated, true);
      const rB = await clientB.run(
        `return { len: bigStr.length, p: await tools.market.price({}), txt: artifacts.text(savedArt) };`,
      );
      assert.equal(rB.ok, true);
      assert.deepEqual(rB.result, { len: 160_000, p: 1234, txt: 'ts-persisted-blob' });
    } finally {
      await clientB.close();
    }
  } finally {
    await clientA.close();
  }
  console.log('  PASS  ts-sdk-durability-and-rpc');
}

function extractArrayLiteral(filePath, constName) {
  const src = readFileSync(filePath, 'utf8');
  const startMarker = `const ${constName} = [`;
  const idx = src.indexOf(startMarker);
  assert.ok(idx >= 0, `could not find ${startMarker} in ${filePath}`);
  let i = idx + startMarker.length - 1;
  let depth = 0;
  let quote = null;
  let escaped = false;
  let inLineComment = false;
  let inBlockComment = false;
  for (; i < src.length; i++) {
    const ch = src[i];
    const next = src[i + 1];
    if (inLineComment) {
      if (ch === '\n') inLineComment = false;
      continue;
    }
    if (inBlockComment) {
      if (ch === '*' && next === '/') {
        inBlockComment = false;
        i++;
      }
      continue;
    }
    if (quote) {
      if (escaped) {
        escaped = false;
        continue;
      }
      if (ch === '\\') {
        escaped = true;
        continue;
      }
      if (ch === quote) quote = null;
      continue;
    }
    if (ch === '/' && next === '/') {
      inLineComment = true;
      i++;
      continue;
    }
    if (ch === '/' && next === '*') {
      inBlockComment = true;
      i++;
      continue;
    }
    if (ch === "'" || ch === '"' || ch === '`') {
      quote = ch;
      continue;
    }
    if (ch === '[') depth++;
    else if (ch === ']') {
      depth--;
      if (depth === 0) {
        const expr = src.slice(idx + startMarker.length - 1, i + 1);
        return vm.runInNewContext(`(${expr})`);
      }
    }
  }
  throw new Error(`unterminated array ${constName} in ${filePath}`);
}

async function testZeroDiagnosticOracle() {
  const conf = extractArrayLiteral(join(ROOT, 'tests/conformance.mjs'), 'CASES');
  const t262 = extractArrayLiteral(join(ROOT, 'tests/test262-core.mjs'), 'CASES').filter(
    (c) => !c.pending,
  );
  const realSingle = extractArrayLiteral(join(ROOT, 'tests/real-libs.mjs'), 'SINGLE_FILE_SUITES');
  const allCases = [
    ...conf.map((c) => ({ suite: 'conformance', name: c.name, src: c.src, ts: !!c.ts })),
    ...t262.map((c) => ({ suite: 'test262-core', name: c.name, src: c.src, ts: !!c.ts })),
    ...realSingle.map((c) => ({ suite: 'real-libs', name: c.name, src: c.src, ts: !!c.ts })),
  ];

  const client = new IbexAgentClient({
    binary: BIN,
    sandboxOs: SANDBOX_OS,
    webCore: 'all',
  });
  const failures = [];
  const unexpectedWarnings = [];
  let checkedCount = 0;
  try {
    for (const c of allCases) {
      if (c.name === 'ts-namespace') {
        // TS(1235) forbids `namespace` inside async-IIFE snippet bodies (compiler rule, not preflight).
        continue;
      }
      checkedCount++;
      const filename = c.ts ? `${c.name}.ts` : `${c.name}.js`;
      const res = await client.check(c.src, filename);
      const preDiags = res.preflightDiagnostics || [];
      const compDiags = res.compileDiagnostics || [];
      const errors = [...preDiags.filter((d) => d.severity === 'error'), ...compDiags];
      const warns = preDiags.filter((d) => d.severity === 'warning');
      for (const w of warns) {
        // `verify-sweep-gc-aot-regexp-array-ta` intentionally probes an undefined global inside try/catch.
        const isIntentional =
          c.name === 'verify-sweep-gc-aot-regexp-array-ta' &&
          w.code === 'E_UNBOUND_IDENT' &&
          String(w.message || '').includes('__ibex_missing_global_xyz__');
        if (!isIntentional) {
          unexpectedWarnings.push({ suite: c.suite, name: c.name, w });
        }
      }
      if (!res.ok || errors.length > 0) {
        failures.push({ suite: c.suite, name: c.name, filename, res });
      }
    }

    // Multi-file TypeScript module graph from real-libs
    const mfFiles = {
      'types.ts': `
export enum Priority { Low = 1, Medium = 2, High = 3 }
export interface Task {
  readonly id: number;
  title: string;
  priority: Priority;
}
`,
      'store.ts': `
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
`,
      'format.ts': `
import { Priority, type Task } from './types';
export default function formatTask(t: Task): string {
  const label = t.priority === Priority.High ? "!" : t.priority === Priority.Medium ? "*" : ".";
  return \`#\${t.id}[\${label}]\${t.title}\`;
}
`,
      'index.ts': `
export * from './types';
export { Repository, nextId, createTask } from './store';
export { default as formatTask } from './format';
`,
      'main.ts': `
import { Priority, Repository, nextId, createTask, formatTask, type Task } from './index';
const before = nextId;
const repo = new Repository<Task>();
repo.add(createTask("ship", Priority.High));
repo.add(createTask("docs", Priority.Low));
repo.add(createTask("perf", Priority.Medium));
const after = nextId;
const urgent = repo.find(t => t.priority >= Priority.Medium).map(formatTask);
console.log(before, after, repo.count(), urgent.join("|"));
`,
    };
    for (const [rel, src] of Object.entries(mfFiles)) {
      if (rel !== 'main.ts') await client.putModule(rel, src);
    }
    checkedCount++;
    const mfRes = await client.check(mfFiles['main.ts'], 'main.ts');
    const mfDiags = [
      ...(mfRes.preflightDiagnostics || []),
      ...(mfRes.compileDiagnostics || []),
    ];
    const mfErrors = mfDiags.filter(
      (d) => d.severity === 'error' || String(d.code || '').startsWith('E_'),
    );
    if (!mfRes.ok || mfErrors.length > 0) {
      failures.push({
        suite: 'real-libs',
        name: 'multi-file-ts-module-graph',
        filename: 'main.ts',
        res: mfRes,
      });
    }
  } finally {
    await client.close();
  }

  assert.ok(checkedCount >= 170, `expected >= 170 checked corpus cases, got ${checkedCount}`);
  if (failures.length > 0 || unexpectedWarnings.length > 0) {
    for (const f of failures) {
      console.error('FALSE POSITIVE ERROR:', f.suite, f.name, JSON.stringify(f.res, null, 2));
    }
    for (const u of unexpectedWarnings) {
      console.error('UNEXPECTED WARNING:', u.suite, u.name, JSON.stringify(u.w));
    }
    process.exit(1);
  }
  console.log(`  PASS  ts-sdk-zero-diagnostic-oracle (${checkedCount}/${checkedCount}, 0 false positives)`);
}

async function testPathResolutionPreparedSchemaAndFastClose() {
  const origPath = process.env.PATH;
  const tmp = mkdtempSync(join(tmpdir(), 'ibex3-sdk-path-'));
  try {
    const decoyDir = join(tmp, 'decoy');
    const binDir = join(tmp, 'custom-bin');
    mkdirSync(decoyDir);
    mkdirSync(binDir);
    const decoy = join(decoyDir, 'ibex3-agent');
    writeFileSync(decoy, '#!/bin/sh\nexit 1\n');
    chmodSync(decoy, 0o644); // non-executable decoy must be skipped
    symlinkSync(resolve(BIN), join(binDir, 'ibex3-agent'));

    // 1. Bare default binary name resolves against caller PATH outside system defaults
    process.env.PATH = `${decoyDir}${delimiter}${binDir}`;
    const client = new IbexAgentClient({ sandboxOs: SANDBOX_OS });
    try {
      const chk = await client.check('return 1 + 2;');
      assert.equal(chk.ok, true);

      // 2. runPrepared forwards resultSchema and rollbackOnInvalidResult identically to run()
      const directBad = await client.run('return 42;', { resultSchema: { type: 'string' } });
      assert.equal(directBad.ok, false);
      assert.equal(directBad.error?.kind, 'result_schema_invalid');

      const prep = await client.prepare('const prepGhost = 7; return 42;');
      const prepBad = await client.runPrepared(prep.preparedId, null, {
        resultSchema: { type: 'string' },
        rollbackOnInvalidResult: true,
      });
      assert.equal(prepBad.ok, false);
      assert.equal(prepBad.error?.kind, 'result_schema_invalid');
      const desc = await client.describe();
      assert.equal(
        (desc.bindings || []).some((b) => b.name === 'prepGhost'),
        false,
        'rollbackOnInvalidResult must revert prepared turn bindings',
      );

      const prepOk = await client.runPrepared(prep.preparedId, null, {
        resultSchema: { type: 'number' },
      });
      assert.equal(prepOk.ok, true);
      assert.equal(prepOk.result, 42);
    } finally {
      await client.close();
    }

    // 3. Genuinely missing bare binary fails cleanly with ENOENT without spawning arbitrary paths
    const missing = new IbexAgentClient({ binary: 'ibex3-agent-definitely-missing-xyz' });
    await assert.rejects(
      () => missing.check('return 1;'),
      (err) => err instanceof WorkerError && err.code === 'spawn_error' && err.cause?.code === 'ENOENT',
    );
    await missing.close();

    // Empty PATH also fails cleanly with ENOENT
    process.env.PATH = '';
    const emptyPathClient = new IbexAgentClient();
    await assert.rejects(
      () => emptyPathClient.check('return 1;'),
      (err) => err instanceof WorkerError && err.code === 'spawn_error' && err.cause?.code === 'ENOENT',
    );
    await emptyPathClient.close();
  } finally {
    if (origPath === undefined) delete process.env.PATH;
    else process.env.PATH = origPath;
    rmSync(tmp, { recursive: true, force: true });
  }

  // 4. Closing an idle worker must not keep the Node parent event loop alive for 2 seconds
  const sdkUrl = pathToFileURL(join(ROOT, 'sdk/ts/ibex3_agent.mjs')).href;
  const script = `
    import { IbexAgentClient } from ${JSON.stringify(sdkUrl)};
    const client = new IbexAgentClient({ binary: ${JSON.stringify(BIN)}, sandboxOs: ${JSON.stringify(SANDBOX_OS)} });
    const chk = await client.check("return 1;");
    if (!chk.ok) throw new Error("check failed");
    await client.close();
  `;
  const t0 = performance.now();
  const child = spawnSync(process.execPath, ['--input-type=module', '-e', script], {
    encoding: 'utf8',
    timeout: 5000,
  });
  const elapsedMs = performance.now() - t0;
  assert.equal(child.status, 0, `child exited with ${child.status}: ${child.stderr}`);
  assert.ok(
    elapsedMs < 1000,
    `parent Node process took ${elapsedMs.toFixed(1)}ms after close(); forced-shutdown timer likely still referenced`,
  );
  console.log(`  PASS  ts-sdk-path-prepared-schema-and-fast-close (${elapsedMs.toFixed(0)}ms exit)`);

  // 5. Pass 11: close() after stdin error must terminate worker (not leak live PID)
  const cErr = new IbexAgentClient({ binary: BIN, sandboxOs: SANDBOX_OS, abortOnStdinEof: false });
  await cErr.describe();
  const errPid = cErr._proc.pid;
  cErr._proc.stdin.emit('error', new Error('EPIPE'));
  await cErr.close();
  assert.ok(
    cErr._proc.exitCode !== null || cErr._proc.signalCode !== null,
    `worker pid ${errPid} leaked after stdin_error + close()`,
  );
  console.log('  PASS  ts-sdk-close-terminates-worker-after-stdin-error');
}

await testTsSdkE2e();
await testZeroDiagnosticOracle();
await testPathResolutionPreparedSchemaAndFastClose();
console.log('Node/TS SDK E2E summary: 3/3 passed, 0 failed.');
