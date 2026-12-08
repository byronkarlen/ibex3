#!/usr/bin/env node
/**
 * Track 2 unified benchmark runner: 4 complete applications (Go vs Pure-TS vs Ibex Hybrid).
 * Measures warm/cold runtime, p50/p99/p99.9/max latency, HTTP req/s (a2), peak RSS,
 * binary size, and clean vs incremental build times. Verifies exact output parity.
 */
import { createHmac } from 'node:crypto';
import { spawn, spawnSync } from 'node:child_process';
import { mkdirSync, readFileSync, rmSync, statSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { performance } from 'node:perf_hooks';

const REPO = resolve('/Users/ccheever/projects/ibex3');
const BENCH = join(REPO, 'bench/go-vs-ibx');
const T2 = join(BENCH, 'track2');
const IBEX = join(REPO, 'target/release/ibex');
const AOT_RT = join(REPO, 'target/release/libibex_standalone_aot_rt.a');
const WORKSPACE_TOML = join(T2, 'Cargo.toml');

function timed(cmd, args, opts = {}) {
  const t0 = performance.now();
  const r = spawnSync(cmd, args, { encoding: 'utf8', maxBuffer: 64 * 1024 * 1024, ...opts });
  const ms = performance.now() - t0;
  if (r.status !== 0) {
    throw new Error(`Command failed (${r.status}): ${cmd} ${args.join(' ')}\n${r.stderr}\n${r.stdout}`);
  }
  return { ms, stdout: r.stdout, stderr: r.stderr };
}

function parseRssKib(stderr) {
  const m = stderr.match(/(\d+)\s+maximum resident set size/);
  return m ? Math.round(Number(m[1]) / 1024) : null;
}

function runWithTime(cmd, args, opts = {}) {
  const t0 = performance.now();
  const r = spawnSync('/usr/bin/time', ['-l', cmd, ...args], {
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    ...opts,
  });
  const wall_ms = performance.now() - t0;
  if (r.status !== 0) {
    throw new Error(`Run failed (${r.status}): ${cmd} ${args.join(' ')}\n${r.stderr}\n${r.stdout}`);
  }
  return { wall_ms, stdout: r.stdout.trim(), rss_kib: parseRssKib(r.stderr) };
}

function stats(arr) {
  const s = [...arr].sort((a, b) => a - b);
  const n = s.length;
  const mean = s.reduce((a, b) => a + b, 0) / n;
  return {
    mean: Number(mean.toFixed(2)),
    p50: Number(s[Math.floor(n * 0.5)].toFixed(2)),
    p99: Number(s[Math.min(n - 1, Math.floor(n * 0.99))].toFixed(2)),
    max: Number(s[n - 1].toFixed(2)),
  };
}

function withTempEdit(filePath, suffix, fn) {
  const orig = readFileSync(filePath, 'utf8');
  try {
    writeFileSync(filePath, orig + suffix);
    return fn();
  } finally {
    writeFileSync(filePath, orig);
  }
}

function buildGoApp(appId, workDir) {
  const srcDir = join(T2, appId, 'go');
  const bin = join(workDir, `${appId}-go`);
  const cleanCache = join(workDir, `gocache-${appId}`);
  mkdirSync(cleanCache, { recursive: true });
  const envClean = { ...process.env, GOCACHE: cleanCache };
  const clean = timed('go', ['build', '-o', bin, '.'], { cwd: srcDir, env: envClean });
  const incr = withTempEdit(join(srcDir, 'main.go'), '\n// bench-incr-edit\n', () =>
    timed('go', ['build', '-o', bin, '.'], { cwd: srcDir, env: envClean }),
  );
  return {
    bin,
    binary_bytes: statSync(bin).size,
    compile_clean_ms: Number(clean.ms.toFixed(1)),
    compile_incr_ms: Number(incr.ms.toFixed(1)),
  };
}

function buildPureTsApp(appId, workDir) {
  const srcFile = join(T2, appId, 'pure-ts/app.ts');
  const bin = join(workDir, `${appId}-pure-ts-aot`);
  const aot = timed(IBEX, ['build', '--aot', '--aot-rt', AOT_RT, srcFile, '-o', bin]);
  return {
    srcFile,
    aotBin: bin,
    src_bytes: statSync(srcFile).size,
    ibex_runtime_bytes: statSync(IBEX).size,
    aot_binary_bytes: statSync(bin).size,
    aot_compile_ms: Number(aot.ms.toFixed(1)),
  };
}

function buildHybridApp(appId, pkgName, workDir, measureCleanTarget) {
  const hDir = join(T2, appId, 'hybrid');
  let cleanMs = null;
  if (measureCleanTarget) {
    const freshTarget = join(workDir, `cargo-clean-${appId}`);
    cleanMs = Number(
      timed('cargo', ['build', '--release', '--manifest-path', WORKSPACE_TOML, '-p', pkgName], {
        env: { ...process.env, CARGO_TARGET_DIR: freshTarget },
      }).ms.toFixed(1),
    );
    rmSync(freshTarget, { recursive: true, force: true });
  }
  // Ensure warm workspace build is up to date before timing incremental single-file edits
  timed('cargo', ['build', '--release', '--manifest-path', WORKSPACE_TOML, '-p', pkgName]);
  const incrIbx = withTempEdit(join(hDir, 'kernel.ibx.ts'), '\n// bench-incr-edit\n', () =>
    timed('cargo', ['build', '--release', '--manifest-path', WORKSPACE_TOML, '-p', pkgName]),
  );
  const incrTs = withTempEdit(join(hDir, 'app.ts'), '\n// bench-incr-edit\n', () =>
    timed('cargo', ['build', '--release', '--manifest-path', WORKSPACE_TOML, '-p', pkgName]),
  );
  const incrRs = withTempEdit(join(hDir, 'src/main.rs'), '\n// bench-incr-edit\n', () =>
    timed('cargo', ['build', '--release', '--manifest-path', WORKSPACE_TOML, '-p', pkgName]),
  );
  // Restore clean build matching original unmodified files
  timed('cargo', ['build', '--release', '--manifest-path', WORKSPACE_TOML, '-p', pkgName]);
  const bin = join(T2, 'target/release', pkgName);
  return {
    bin,
    binary_bytes: statSync(bin).size,
    compile_clean_ms: cleanMs,
    compile_incr_ibx_ms: Number(incrIbx.ms.toFixed(1)),
    compile_incr_ts_ms: Number(incrTs.ms.toFixed(1)),
    compile_incr_rs_ms: Number(incrRs.ms.toFixed(1)),
  };
}

function xorshift32(state) {
  let x = state.v >>> 0;
  x ^= (x << 13) >>> 0;
  x ^= x >>> 17;
  x ^= (x << 5) >>> 0;
  state.v = x >>> 0;
  return state.v;
}

// =========================================================================
// A1: Streaming NDJSON Log Pipeline (200,000 lines, ~16 MB)
// =========================================================================
function benchA1(work) {
  const dir = join(work, 'a1');
  mkdirSync(dir, { recursive: true });
  const inp = join(dir, 'logs.ndjson');
  const svcs = ['auth', 'pay', 'edge', 'api', 'billing', 'search', 'media', 'notify', 'custom-x'];
  const paths = ['/health', '/api/users/42', '/api/users/99', '/api/orders/7', '/api/orders/81', '/static/app.js'];
  const msgs = ['ok', 'slow \\"db\\"', 'retry', 'timeout'];
  const rng = { v: 0x13579bdf };
  const N = 200000;
  const chunks = [];
  for (let i = 0; i < N; i++) {
    const r = xorshift32(rng);
    const lvl = r % 4;
    const svc = svcs[(r >>> 3) % svcs.length];
    const p = paths[(r >>> 7) % paths.length];
    const ms = (r >>> 11) % 280;
    const msg = msgs[(r >>> 20) & 3];
    if ((i & 1) === 0) {
      chunks.push(`{"ts":${i},"lvl":${lvl},"svc":"${svc}","path":"${p}","ms":${ms},"msg":"${msg}"}\n`);
    } else {
      chunks.push(`{"svc":"${svc}","path":"${p}","ms":${ms},"lvl":${lvl},"msg":"${msg}","ts":${i}}\n`);
    }
  }
  writeFileSync(inp, chunks.join(''));
  const inputBytes = statSync(inp).size;

  const goB = buildGoApp('a1-logpipe', dir);
  const tsB = buildPureTsApp('a1-logpipe', dir);
  const hyB = buildHybridApp('a1-logpipe', 'a1-logpipe-hybrid', dir, true);

  const arms = [
    { name: 'go', cmd: goB.bin, args: [], build: goB },
    { name: 'pure-ts-interp', cmd: IBEX, args: ['run', tsB.srcFile], build: { src_bytes: tsB.src_bytes, ibex_runtime_bytes: tsB.ibex_runtime_bytes, compile_ms: 0 } },
    { name: 'pure-ts-aot', cmd: tsB.aotBin, args: [], build: { binary_bytes: tsB.aot_binary_bytes, compile_clean_ms: tsB.aot_compile_ms } },
    { name: 'hybrid-interp', cmd: hyB.bin, args: ['--mode', 'interp'], build: hyB },
    { name: 'hybrid-aot', cmd: hyB.bin, args: ['--mode', 'aot'], build: hyB },
  ];

  const outRes = { input_lines: N, input_bytes: inputBytes, arms: {} };
  let refKey = null;
  for (const a of arms) {
    const outFile = join(dir, `out-${a.name}.json`);
    const walls = [];
    const execs = [];
    let maxRss = 0;
    let key = '';
    const runs = a.name === 'pure-ts-interp' ? 4 : 7;
    for (let i = 0; i < runs; i++) {
      const r = runWithTime(a.cmd, [...a.args, inp, outFile]);
      const p = r.stdout.split(/\s+/);
      if (p[0] !== 'OK') throw new Error(`a1 ${a.name} bad stdout: ${r.stdout}`);
      key = `${p[1]}:${p[2]}:${p[3]}:${p[4]}`;
      if (i > 0) {
        walls.push(r.wall_ms);
        execs.push(Number(p[5]));
      }
      if (r.rss_kib > maxRss) maxRss = r.rss_kib;
    }
    if (refKey === null) refKey = key;
    else if (key !== refKey) throw new Error(`a1 ${a.name} mismatch: ${key} vs ${refKey}`);
    const cold = runWithTime(a.cmd, [...a.args, inp, outFile]);
    outRes.arms[a.name] = {
      checksum: key,
      wall_ms: stats(walls),
      exec_ms: stats(execs),
      cold_wall_ms: Number(cold.wall_ms.toFixed(2)),
      rss_kib: maxRss,
      mb_per_sec: Number(((inputBytes / 1048576) / (stats(execs).mean / 1000)).toFixed(1)),
      build: a.build,
    };
  }
  console.log(
    `a1-logpipe (200k lines, ${(inputBytes / 1048576).toFixed(1)}MiB) | ` +
      `go=${outRes.arms.go.exec_ms.mean}ms | pure-ts(i/a)=${outRes.arms['pure-ts-interp'].exec_ms.mean}/${outRes.arms['pure-ts-aot'].exec_ms.mean}ms | ` +
      `hybrid(i/a)=${outRes.arms['hybrid-interp'].exec_ms.mean}/${outRes.arms['hybrid-aot'].exec_ms.mean}ms`,
  );
  return outRes;
}

// =========================================================================
// A2: Multi-Tenant HTTP/1.1 Webhook Gateway (C11 Keep-Alive load client)
// =========================================================================
const A2_LOAD_C = `
#include <arpa/inet.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

typedef struct {
  int port;
  int tid;
  int warmup;
  int reqs;
  const char *req_buf;
  size_t req_len;
  const char *expect_sub;
  double *lat_us;
  int ok;
} WorkerArg;

static double now_us(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (double)ts.tv_sec * 1e6 + (double)ts.tv_nsec * 1e-3;
}

static int send_all(int fd, const char *buf, size_t n) {
  size_t off = 0;
  while (off < n) {
    ssize_t w = send(fd, buf + off, n - off, 0);
    if (w <= 0) return -1;
    off += (size_t)w;
  }
  return 0;
}

static int read_http_response(int fd, char *buf, size_t cap, size_t *out_len) {
  size_t have = 0;
  char *hdr_end = NULL;
  size_t content_len = 0;
  while (have < cap - 1) {
    ssize_t r = recv(fd, buf + have, cap - 1 - have, 0);
    if (r <= 0) return -1;
    have += (size_t)r;
    buf[have] = '\\0';
    if (!hdr_end) {
      hdr_end = strstr(buf, "\\r\\n\\r\\n");
      if (hdr_end) {
        const char *cl = strcasestr(buf, "Content-Length:");
        if (cl && cl < hdr_end) content_len = (size_t)strtoul(cl + 15, NULL, 10);
      }
    }
    if (hdr_end) {
      size_t body_have = have - (size_t)((hdr_end + 4) - buf);
      if (body_have >= content_len) {
        *out_len = have;
        return 0;
      }
    }
  }
  return -1;
}

static void *worker_fn(void *vp) {
  WorkerArg *a = (WorkerArg *)vp;
  int fd = socket(AF_INET, SOCK_STREAM, 0);
  if (fd < 0) return NULL;
  int one = 1;
  setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
  struct sockaddr_in sa;
  memset(&sa, 0, sizeof(sa));
  sa.sin_family = AF_INET;
  sa.sin_port = htons((uint16_t)a->port);
  sa.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  if (connect(fd, (struct sockaddr *)&sa, sizeof(sa)) != 0) { close(fd); return NULL; }
  char resp[4096];
  int total = a->warmup + a->reqs;
  for (int i = 0; i < total; i++) {
    double t0 = now_us();
    if (send_all(fd, a->req_buf, a->req_len) != 0) { close(fd); return NULL; }
    size_t rlen = 0;
    if (read_http_response(fd, resp, sizeof(resp), &rlen) != 0) { close(fd); return NULL; }
    double t1 = now_us();
    if (strstr(resp, " 200 ") == NULL || strstr(resp, a->expect_sub) == NULL) {
      fprintf(stderr, "tid %d bad resp: %.*s\\n", a->tid, (int)rlen, resp);
      close(fd);
      return NULL;
    }
    if (i >= a->warmup) a->lat_us[i - a->warmup] = t1 - t0;
  }
  close(fd);
  a->ok = 1;
  return NULL;
}

static int cmp_d(const void *a, const void *b) {
  double da = *(const double *)a, db = *(const double *)b;
  return (da > db) - (da < db);
}

int main(int argc, char **argv) {
  if (argc < 7) return 2;
  int port = atoi(argv[1]);
  int threads = atoi(argv[2]);
  int warmup = atoi(argv[3]);
  int reqs = atoi(argv[4]);
  const char *req_path = argv[5];
  const char *expect_sub = argv[6];
  FILE *f = fopen(req_path, "rb");
  if (!f) return 3;
  fseek(f, 0, SEEK_END);
  size_t req_len = (size_t)ftell(f);
  fseek(f, 0, SEEK_SET);
  char *req_buf = (char *)malloc(req_len + 1);
  if (fread(req_buf, 1, req_len, f) != req_len) return 4;
  fclose(f);

  pthread_t *ths = (pthread_t *)calloc((size_t)threads, sizeof(pthread_t));
  WorkerArg *args = (WorkerArg *)calloc((size_t)threads, sizeof(WorkerArg));
  double *all = (double *)malloc((size_t)(threads * reqs) * sizeof(double));
  double t0 = now_us();
  for (int i = 0; i < threads; i++) {
    args[i] = (WorkerArg){port, i, warmup, reqs, req_buf, req_len, expect_sub, all + i * reqs, 0};
    pthread_create(&ths[i], NULL, worker_fn, &args[i]);
  }
  for (int i = 0; i < threads; i++) pthread_join(ths[i], NULL);
  double elapsed_s = (now_us() - t0) / 1e6;
  for (int i = 0; i < threads; i++) if (!args[i].ok) return 5;
  int total = threads * reqs;
  qsort(all, (size_t)total, sizeof(double), cmp_d);
  double sum = 0.0;
  for (int i = 0; i < total; i++) sum += all[i];
  double mean = sum / (double)total;
  double rps = (double)(threads * (warmup + reqs)) / elapsed_s;
  printf("LOAD_OK %.1f %.2f %.2f %.2f %.2f %.2f\\n",
         rps, mean, all[total / 2], all[(total * 99) / 100], all[(total * 999) / 1000], all[total - 1]);
  return 0;
}
`;

async function runA2ServerArm(name, cmd, baseArgs, loadBin, reqFile, expectSub, secret) {
  const tStart = performance.now();
  const proc = spawn('/usr/bin/time', ['-l', cmd, ...baseArgs, '--port', '0', '--secret', secret], {
    stdio: ['ignore', 'pipe', 'pipe'],
  });
  let stderr = '';
  proc.stderr.on('data', (d) => { stderr += d.toString(); });
  const { port, readyMs } = await new Promise((resolveP, rejectP) => {
    let buf = '';
    const timer = setTimeout(() => rejectP(new Error(`a2 ${name} READY timeout`)), 10000);
    proc.stdout.on('data', (d) => {
      buf += d.toString();
      const m = buf.match(/READY\s+(\d+)/);
      if (m) {
        clearTimeout(timer);
        resolveP({ port: Number(m[1]), readyMs: performance.now() - tStart });
      }
    });
    proc.on('exit', (code) => {
      clearTimeout(timer);
      rejectP(new Error(`a2 ${name} exited early (${code}): ${stderr}`));
    });
  });

  // 8 concurrent Keep-Alive connections, 250 warmup + 2500 measured = 20,000 measured reqs
  const load = timed(loadBin, [String(port), '8', '250', '2500', reqFile, expectSub]);
  const m = load.stdout.trim().match(/^LOAD_OK\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)$/);
  if (!m) throw new Error(`a2 ${name} bad load output: ${load.stdout}`);

  await fetch(`http://127.0.0.1:${port}/__shutdown`, { method: 'POST' }).catch(() => {});
  await new Promise((res) => proc.on('exit', res));
  return {
    ready_ms: Number(readyMs.toFixed(2)),
    req_per_sec: Number(m[1]),
    lat_us: {
      mean: Number(m[2]),
      p50: Number(m[3]),
      p99: Number(m[4]),
      p999: Number(m[5]),
      max: Number(m[6]),
    },
    rss_kib: parseRssKib(stderr),
  };
}

async function benchA2(work) {
  const dir = join(work, 'a2');
  mkdirSync(dir, { recursive: true });
  const loadC = join(dir, 'load.c');
  const loadBin = join(dir, 'load.bin');
  writeFileSync(loadC, A2_LOAD_C);
  timed('clang', ['-O3', '-pthread', loadC, '-o', loadBin]);

  const secret = 'bench-secret-key-2026';
  const body = '{"event":"charge","amount":12500,"user":"alice_42"}';
  const sig = createHmac('sha256', secret).update(body).digest('hex');
  const rawReq =
    `POST /webhook/alpha HTTP/1.1\r\n` +
    `Host: 127.0.0.1\r\n` +
    `Connection: keep-alive\r\n` +
    `Content-Type: application/json\r\n` +
    `X-Signature: ${sig}\r\n` +
    `Content-Length: ${Buffer.byteLength(body)}\r\n\r\n` +
    body;
  const reqFile = join(dir, 'req.http');
  writeFileSync(reqFile, rawReq);
  const expectSub = '{"ok":true,"tenant":0,"allow":true,"fee":260,"user":"alice_42"}';

  const goB = buildGoApp('a2-edge-router', dir);
  const hyB = buildHybridApp('a2-edge-router', 'a2-edge-router-hybrid', dir, false);

  const goRun = await runA2ServerArm('go', goB.bin, [], loadBin, reqFile, expectSub, secret);
  const hyInterp = await runA2ServerArm('hybrid-interp', hyB.bin, ['--mode', 'interp'], loadBin, reqFile, expectSub, secret);
  const hyAot = await runA2ServerArm('hybrid-aot', hyB.bin, ['--mode', 'aot'], loadBin, reqFile, expectSub, secret);

  const outRes = {
    requests_measured: 20000,
    concurrency: 8,
    note: 'pure-ts omitted (ibex-standalone has no node:http server)',
    arms: {
      go: { ...goRun, build: goB },
      'hybrid-interp': { ...hyInterp, build: hyB },
      'hybrid-aot': { ...hyAot, build: hyB },
    },
  };
  console.log(
    `a2-edge-router (20k reqs, 8 conns) | ` +
      `go=${goRun.req_per_sec} req/s (p99=${goRun.lat_us.p99}us, p99.9=${goRun.lat_us.p999}us) | ` +
      `hybrid-i=${hyInterp.req_per_sec} req/s (p99=${hyInterp.lat_us.p99}us) | ` +
      `hybrid-a=${hyAot.req_per_sec} req/s (p99=${hyAot.lat_us.p99}us, p99.9=${hyAot.lat_us.p999}us)`,
  );
  return outRes;
}

// =========================================================================
// A3: 240Hz Entity Simulation & Snapshot Engine (4096 entities x 1000 ticks)
// =========================================================================
function benchA3(work) {
  const dir = join(work, 'a3');
  mkdirSync(dir, { recursive: true });
  const N = 4096;
  const T = 1000;

  const goB = buildGoApp('a3-simtick', dir);
  const tsB = buildPureTsApp('a3-simtick', dir);
  const hyB = buildHybridApp('a3-simtick', 'a3-simtick-hybrid', dir, false);

  const arms = [
    { name: 'go', cmd: goB.bin, args: [], build: goB },
    { name: 'pure-ts-interp', cmd: IBEX, args: ['run', tsB.srcFile], build: { src_bytes: tsB.src_bytes, ibex_runtime_bytes: tsB.ibex_runtime_bytes, compile_ms: 0 } },
    { name: 'pure-ts-aot', cmd: tsB.aotBin, args: [], build: { binary_bytes: tsB.aot_binary_bytes, compile_clean_ms: tsB.aot_compile_ms } },
    { name: 'hybrid-interp', cmd: hyB.bin, args: ['--mode', 'interp'], build: hyB },
    { name: 'hybrid-aot', cmd: hyB.bin, args: ['--mode', 'aot'], build: hyB },
  ];

  const outRes = { entities: N, ticks: T, arms: {} };
  let refKey = null;
  for (const a of arms) {
    const snapDir = join(dir, `snap-${a.name}`);
    const runs = a.name === 'pure-ts-interp' ? 2 : 5;
    let best = null;
    let maxRss = 0;
    const walls = [];
    for (let i = 0; i < runs; i++) {
      rmSync(snapDir, { recursive: true, force: true });
      mkdirSync(snapDir, { recursive: true });
      const r = runWithTime(a.cmd, [...a.args, '--entities', String(N), '--ticks', String(T), '--snap-dir', snapDir]);
      const p = r.stdout.split(/\s+/);
      if (p[0] !== 'OK') throw new Error(`a3 ${a.name} bad stdout: ${r.stdout}`);
      const key = `${p[1]}:${p[2]}`;
      if (refKey === null) refKey = key;
      else if (key !== refKey) throw new Error(`a3 ${a.name} hash/score mismatch: ${key} vs ${refKey}`);
      const rec = {
        checksum: key,
        tick_us: {
          mean: Number(p[3]),
          p50: Number(p[4]),
          p99: Number(p[5]),
          p999: Number(p[6]),
          max: Number(p[7]),
        },
        wall_ms: Number(r.wall_ms.toFixed(2)),
      };
      walls.push(r.wall_ms);
      if (r.rss_kib > maxRss) maxRss = r.rss_kib;
      if (!best || rec.tick_us.mean < best.tick_us.mean) best = rec;
    }
    outRes.arms[a.name] = {
      ...best,
      wall_stats_ms: stats(walls),
      rss_kib: maxRss,
      build: a.build,
    };
  }
  console.log(
    `a3-simtick (${N} ent x ${T} ticks) | ` +
      `go=${outRes.arms.go.tick_us.mean}us (p99.9=${outRes.arms.go.tick_us.p999}us) | ` +
      `pure-ts(i/a)=${outRes.arms['pure-ts-interp'].tick_us.mean}/${outRes.arms['pure-ts-aot'].tick_us.mean}us | ` +
      `hybrid(i/a)=${outRes.arms['hybrid-interp'].tick_us.mean}/${outRes.arms['hybrid-aot'].tick_us.mean}us (p99.9=${outRes.arms['hybrid-aot'].tick_us.p999}us)`,
  );
  return outRes;
}

// =========================================================================
// A4: Multi-File Code & Doc Indexer CLI (800 files, ~8 MB)
// =========================================================================
function benchA4(work) {
  const dir = join(work, 'a4');
  const corpus = join(dir, 'corpus');
  mkdirSync(corpus, { recursive: true });
  const exts = ['.ts', '.rs', '.go', '.md'];
  const vocab = [
    'auth', 'token', 'parser', 'buffer', 'index', 'score', 'kernel', 'engine',
    'router', 'policy', 'client', 'server', 'stream', 'worker', 'metric', 'config',
    'schema', 'memory', 'vector', 'matrix', 'signal', 'filter', 'window', 'bucket',
    'tenant', 'secret', 'verify', 'digest', 'header', 'packet', 'record', 'cursor',
  ];
  const rng = { v: 0x2468ace1 };
  let totalBytes = 0;
  const NUM_FILES = 800;
  for (let f = 0; f < NUM_FILES; f++) {
    const sub = join(corpus, `pkg_${String(f % 20).padStart(2, '0')}`);
    mkdirSync(sub, { recursive: true });
    const ext = exts[f % exts.length];
    const parts = [];
    for (let w = 0; w < 1200; w++) {
      const r = xorshift32(rng);
      const base = vocab[r % vocab.length];
      const suf = (r >>> 6) % 24;
      const tok = suf < 6 ? base : `${base}_${suf}`;
      parts.push((w % 12 === 11) ? `${tok}\n` : `${tok} `);
    }
    const content = parts.join('');
    totalBytes += Buffer.byteLength(content);
    writeFileSync(join(sub, `file_${String(f).padStart(4, '0')}${ext}`), content);
  }
  const query = 'auth,token,parser,buffer,index,score';

  const goB = buildGoApp('a4-fastindex', dir);
  const tsB = buildPureTsApp('a4-fastindex', dir);
  const hyB = buildHybridApp('a4-fastindex', 'a4-fastindex-hybrid', dir, false);

  const arms = [
    { name: 'go', cmd: goB.bin, args: [], build: goB },
    { name: 'pure-ts-interp', cmd: IBEX, args: ['run', tsB.srcFile], build: { src_bytes: tsB.src_bytes, ibex_runtime_bytes: tsB.ibex_runtime_bytes, compile_ms: 0 } },
    { name: 'pure-ts-aot', cmd: tsB.aotBin, args: [], build: { binary_bytes: tsB.aot_binary_bytes, compile_clean_ms: tsB.aot_compile_ms } },
    { name: 'hybrid-interp', cmd: hyB.bin, args: ['--mode', 'interp'], build: hyB },
    { name: 'hybrid-aot', cmd: hyB.bin, args: ['--mode', 'aot'], build: hyB },
  ];

  const outRes = { files: NUM_FILES, corpus_bytes: totalBytes, query, arms: {} };
  let refKey = null;
  for (const a of arms) {
    const walls = [];
    const execs = [];
    let maxRss = 0;
    let key = '';
    const runs = a.name === 'pure-ts-interp' ? 4 : 8;
    for (let i = 0; i < runs; i++) {
      const r = runWithTime(a.cmd, [...a.args, corpus, query]);
      const p = r.stdout.split(/\s+/);
      if (p[0] !== 'OK') throw new Error(`a4 ${a.name} bad stdout: ${r.stdout}`);
      key = `${p[1]}:${p[2]}:${p[3]}:${p[4]}`;
      if (i > 0) {
        walls.push(r.wall_ms);
        execs.push(Number(p[5]));
      }
      if (r.rss_kib > maxRss) maxRss = r.rss_kib;
    }
    if (refKey === null) refKey = key;
    else if (key !== refKey) throw new Error(`a4 ${a.name} mismatch: ${key} vs ${refKey}`);
    outRes.arms[a.name] = {
      checksum: key,
      wall_ms: stats(walls),
      exec_ms: stats(execs),
      rss_kib: maxRss,
      mb_per_sec: Number(((totalBytes / 1048576) / (stats(walls).mean / 1000)).toFixed(1)),
      build: a.build,
    };
  }
  console.log(
    `a4-fastindex (${NUM_FILES} files, ${(totalBytes / 1048576).toFixed(1)}MiB) | ` +
      `go=${outRes.arms.go.wall_ms.mean}ms | pure-ts(i/a)=${outRes.arms['pure-ts-interp'].wall_ms.mean}/${outRes.arms['pure-ts-aot'].wall_ms.mean}ms | ` +
      `hybrid(i/a)=${outRes.arms['hybrid-interp'].wall_ms.mean}/${outRes.arms['hybrid-aot'].wall_ms.mean}ms`,
  );
  return outRes;
}

async function main() {
  const work = join(tmpdir(), `go-vs-ibx-t2-${process.pid}`);
  mkdirSync(work, { recursive: true });
  const results = { meta: { date: new Date().toISOString(), arch: process.arch }, apps: {} };
  try {
    results.apps['a1-logpipe'] = benchA1(work);
    results.apps['a2-edge-router'] = await benchA2(work);
    results.apps['a3-simtick'] = benchA3(work);
    results.apps['a4-fastindex'] = benchA4(work);
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
  const outPath = join(BENCH, 'results-track2.json');
  writeFileSync(outPath, JSON.stringify(results, null, 2));
  console.log(`\nSaved Track 2 results to ${outPath}`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
