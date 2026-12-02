#!/usr/bin/env node
/**
 * ibex3 IBS0 Launch-Snapshot Benchmark.
 *
 * Compares cold OS process startup time, internal VM boot/restore latency,
 * artifact size, and peak RSS between:
 *   1. Cold `.ibc` boot (`Vm::new` + intrinsic lockdown + module top-level init + `benchMain()`)
 *   2. `IBS0` launch-snapshot restore (`Vm::from_snapshot` + `benchMain()`, skipping intrinsic
 *      bootstrap and module top-level init entirely)
 *
 * Usage:
 *   node bench/snapshot-bench.mjs [--samples 11] [--out bench/results-snapshot.json]
 *
 * @ref LLP 0003#5-relocatable-offset32-snapshots-cratesibex-vmsrcsnapshotrs — IBS0 launch-snapshot benchmark
 */

import { spawnSync } from 'node:child_process';
import { existsSync, mkdirSync, statSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { allWorkloads } from './workloads.mjs';

function parseArgs(argv) {
  const opts = { samples: 11, out: null };
  for (let i = 0; i < argv.length; i++) {
    if (argv[i] === '--samples') opts.samples = Number(argv[++i]);
    else if (argv[i] === '--out') opts.out = argv[++i];
  }
  return opts;
}

function heavyInitWorkload() {
  const numRoutes = 1500;
  const routes = [];
  for (let i = 0; i < numRoutes; i++) {
    routes.push({
      id: i,
      path: `/api/v1/resource_${i}/items`,
      method: i % 2 === 0 ? 'GET' : 'POST',
      auth: (i & 3) !== 0,
      timeoutMs: 1000 + (i % 10) * 250,
      schema: {
        minLen: 3,
        maxLen: 64,
        required: ['id', 'slug', 'region'],
        tags: ['edge', `shard_${i & 7}`, `tier_${i & 3}`],
      },
    });
  }
  const configJson = JSON.stringify({
    service: 'exact3-router',
    version: '3.0.0',
    routes,
  });

  const src = `"use strict";
const RE_EMAIL = /^[a-z0-9._%+-]+@[a-z0-9.-]+\\.[a-z]{2,}$/i;
const RE_SEMVER = /^(\\d+)\\.(\\d+)\\.(\\d+)$/;
const RE_UUID = /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i;
const RE_ROUTE = /^\\/api\\/v(\\d+)\\/([a-z0-9_]+)\\/([a-z]+)$/;
const RE_ISO_DATE = /^(\\d{4})-(\\d{2})-(\\d{2})T(\\d{2}):(\\d{2}):(\\d{2})Z$/;
const RE_SLUG = /^[a-z0-9]+(?:-[a-z0-9]+)*$/;
const RE_HEADING = /^##\\s+(.+)$/gm;
const RE_BOLD = /\\*\\*([^*]+)\\*\\*/g;
const RE_CODE = /\`([^\`]+)\`/g;
const RE_LINK = /\\[([^\\]]+)\\]\\(([^)]+)\\)/g;
const RE_KV = /^([a-z_]+)=([a-z0-9_-]+)$/i;
const RE_SHARD = /^shard_(\\d+)$/;

function vStr(min, max) {
  return (v) => typeof v === "string" && v.length >= min && v.length <= max;
}
function vNum(min, max) {
  return (v) => typeof v === "number" && v >= min && v <= max;
}
function vObj(spec) {
  const keys = Object.keys(spec);
  return (v) => {
    if (typeof v !== "object" || v === null) return false;
    for (let i = 0; i < keys.length; i++) {
      const k = keys[i];
      if (!spec[k](v[k])) return false;
    }
    return true;
  };
}

const RAW_CONFIG = ${JSON.stringify(configJson)};
const CONFIG = JSON.parse(RAW_CONFIG);
const ROUTE_INDEX = new Map();
const ROUTE_VALIDATORS = new Array(CONFIG.routes.length);
for (let i = 0; i < CONFIG.routes.length; i++) {
  const r = CONFIG.routes[i];
  ROUTE_INDEX.set(r.path, r);
  ROUTE_VALIDATORS[i] = vObj({
    id: vNum(0, 100000),
    slug: vStr(r.schema.minLen, r.schema.maxLen),
    region: vStr(2, 16),
  });
}

function benchMain() {
  let score = 0;
  if (RE_EMAIL.test("dev@expo.dev")) score += 1;
  if (RE_SEMVER.test(CONFIG.version)) score += 1;
  if (RE_UUID.test("123e4567-e89b-12d3-a456-426614174000")) score += 1;
  if (RE_ISO_DATE.test("2026-12-02T18:00:00Z")) score += 1;
  if (RE_SLUG.test("exact3-launch-snapshot")) score += 1;
  if (RE_KV.test("env=prod-us1")) score += 1;
  const probe = { id: 42, slug: "caltrain-express", region: "us-west" };
  for (let i = 0; i < CONFIG.routes.length; i++) {
    const r = ROUTE_INDEX.get(CONFIG.routes[i].path);
    if (r && RE_ROUTE.test(r.path) && RE_SHARD.test(r.schema.tags[1]) && ROUTE_VALIDATORS[i](probe)) {
      score += r.timeoutMs;
    }
  }
  const md = "## Hi\\n**ok** \`c\` [x](https://expo.dev)".replace(RE_HEADING, "$1").replace(RE_BOLD, "$1").replace(RE_CODE, "$1").replace(RE_LINK, "$1");
  return score + md.length;
}
`;

  // Compute deterministic expected value in Node directly from the same formula
  let expected = 6;
  for (let i = 0; i < numRoutes; i++) expected += 1000 + (i % 10) * 250;
  const md = '## Hi\n**ok** `c` [x](https://expo.dev)'
    .replace(/^##\s+(.+)$/gm, '$1')
    .replace(/\*\*([^*]+)\*\*/g, '$1')
    .replace(/`([^`]+)`/g, '$1')
    .replace(/\[([^\]]+)\]\(([^)]+)\)/g, '$1');
  expected += md.length;

  return { id: 'boot-heavy-init', src, expected: String(expected) };
}

function runTimed(cmd, args) {
  const isDarwin = process.platform === 'darwin';
  const timeArgs = isDarwin ? ['-l', cmd, ...args] : ['-f', '__IBEX_RSS__ %M', cmd, ...args];
  const t0 = process.hrtime.bigint();
  const r = spawnSync('/usr/bin/time', timeArgs, {
    encoding: 'utf8',
    maxBuffer: 16 * 1024 * 1024,
  });
  const t1 = process.hrtime.bigint();

  let rssKib = 0;
  let bootMs = null;
  for (const line of (r.stderr || '').split('\n')) {
    if (isDarwin) {
      const m = /^\s*(\d+)\s+maximum resident set size/.exec(line);
      if (m) rssKib = Math.round(Number(m[1]) / 1024);
    } else {
      const m = /^__IBEX_RSS__\s+(\d+)/.exec(line);
      if (m) rssKib = Number(m[1]);
    }
    const bm = /^boot_ms=([\d.]+)/.exec(line);
    if (bm) bootMs = Number(bm[1]);
  }
  return {
    code: r.status ?? 1,
    stdout: (r.stdout || '').trim(),
    stderr: r.stderr || '',
    wall_ms: Number(t1 - t0) / 1e6,
    boot_ms: bootMs,
    rss_kib: rssKib,
  };
}

function median(vals) {
  const s = [...vals].sort((a, b) => a - b);
  return s[Math.floor(s.length / 2)];
}

function main() {
  const opts = parseArgs(process.argv.slice(2));
  const ibexBin = process.env.IBEX3_BIN || resolve('target/release/ibex3');
  const ibexCompiler = process.env.IBEX3C_BIN || resolve('target/release/ibex3c');
  if (!existsSync(ibexBin) || !existsSync(ibexCompiler)) {
    console.error(`Missing release binaries (${ibexBin}, ${ibexCompiler}). Run: cargo build --release -p ibex-cli -p ibex-compiler-cli`);
    process.exit(1);
  }

  const workDir = join(tmpdir(), `ibex3-snap-bench-${process.pid}`);
  mkdirSync(workDir, { recursive: true });

  const baseBoots = allWorkloads().filter((w) =>
    w.id === 'boot-empty' || w.id === 'boot-512str' || w.id === 'boot-1400str'
  );
  const workloads = [...baseBoots, heavyInitWorkload()];

  const results = {
    meta: {
      date: new Date().toISOString(),
      platform: `${process.platform}-${process.arch}`,
      samples: opts.samples,
      ibex3_bytes: statSync(ibexBin).size,
    },
    workloads: {},
  };

  console.log(`ibex3 IBS0 launch-snapshot benchmark (${results.meta.platform}, samples=${opts.samples})\n`);
  console.log(
    '  ' +
      'Workload'.padEnd(18) +
      'Cold .ibc (boot)'.padEnd(23) +
      'IBS0 Snap (boot)'.padEnd(23) +
      'Boot / Wall'.padEnd(16) +
      'Cold RSS'.padEnd(11) +
      'Snap RSS'.padEnd(11) +
      '.ibc / .ibs'
  );
  console.log('  ' + '-'.repeat(114));

  for (const w of workloads) {
    const jsFile = join(workDir, `${w.id}.js`);
    const ibcFile = join(workDir, `${w.id}.ibc`);
    const ibsFile = join(workDir, `${w.id}.ibs`);
    writeFileSync(jsFile, w.src);

    const c = spawnSync(ibexCompiler, [jsFile, '-o', ibcFile], { encoding: 'utf8' });
    if (c.status !== 0) {
      throw new Error(`ibex3c failed on ${w.id}: ${c.stderr}`);
    }

    // Build launch snapshot once (executes top-level init, compacts heap, embeds .ibc).
    const s = spawnSync(ibexBin, ['--save-snapshot', ibsFile, ibcFile], { encoding: 'utf8' });
    if (s.status !== 0) {
      throw new Error(`ibex3 --save-snapshot failed on ${w.id}: ${s.stderr}`);
    }

    const ibcBytes = statSync(ibcFile).size;
    const ibsBytes = statSync(ibsFile).size;

    const coldWall = [];
    const coldBoot = [];
    const coldRss = [];
    const snapWall = [];
    const snapBoot = [];
    const snapRss = [];

    // Interleave cold and snapshot samples to minimize drift/thermal bias.
    for (let i = 0; i < opts.samples; i++) {
      const rc = runTimed(ibexBin, ['--print-boot-ms', '--print-result', '--call', 'benchMain', ibcFile]);
      if (rc.code !== 0 || rc.stdout !== w.expected) {
        throw new Error(`cold ${w.id} failed (exit ${rc.code}): got "${rc.stdout}", expected "${w.expected}"\n${rc.stderr}`);
      }
      coldWall.push(rc.wall_ms);
      if (rc.boot_ms !== null) coldBoot.push(rc.boot_ms);
      coldRss.push(rc.rss_kib);

      const rs = runTimed(ibexBin, ['--print-boot-ms', '--print-result', '--load-snapshot', ibsFile, '--call', 'benchMain']);
      if (rs.code !== 0 || rs.stdout !== w.expected) {
        throw new Error(`snap ${w.id} failed (exit ${rs.code}): got "${rs.stdout}", expected "${w.expected}"\n${rs.stderr}`);
      }
      snapWall.push(rs.wall_ms);
      if (rs.boot_ms !== null) snapBoot.push(rs.boot_ms);
      snapRss.push(rs.rss_kib);
    }

    const cWallMed = median(coldWall);
    const cBootMed = median(coldBoot);
    const cRssMed = median(coldRss);
    const sWallMed = median(snapWall);
    const sBootMed = median(snapBoot);
    const sRssMed = median(snapRss);
    const wallSpeedup = cWallMed / sWallMed;
    const bootSpeedup = cBootMed / sBootMed;

    results.workloads[w.id] = {
      expected: w.expected,
      ibc_bytes: ibcBytes,
      ibs_bytes: ibsBytes,
      cold: {
        wall_ms: Number(cWallMed.toFixed(3)),
        boot_ready_ms: Number(cBootMed.toFixed(3)),
        rss_kib: cRssMed,
      },
      snapshot: {
        wall_ms: Number(sWallMed.toFixed(3)),
        boot_ready_ms: Number(sBootMed.toFixed(3)),
        rss_kib: sRssMed,
      },
      boot_speedup: Number(bootSpeedup.toFixed(2)),
      wall_speedup: Number(wallSpeedup.toFixed(2)),
    };

    console.log(
      '  ' +
        w.id.padEnd(18) +
        `${cWallMed.toFixed(2)}ms (${cBootMed.toFixed(2)}ms)`.padEnd(23) +
        `${sWallMed.toFixed(2)}ms (${sBootMed.toFixed(2)}ms)`.padEnd(23) +
        `${bootSpeedup.toFixed(2)}x / ${wallSpeedup.toFixed(2)}x`.padEnd(16) +
        `${(cRssMed / 1024).toFixed(2)} MiB`.padEnd(11) +
        `${(sRssMed / 1024).toFixed(2)} MiB`.padEnd(11) +
        `${(ibcBytes / 1024).toFixed(1)}K / ${(ibsBytes / 1024).toFixed(1)}K`
    );
  }

  if (opts.out) {
    writeFileSync(opts.out, JSON.stringify(results, null, 2) + '\n');
    console.log(`\nWrote ${opts.out}`);
  }
}

main();
