import fs from "node:fs";
import path from "node:path";
import process from "node:process";

interface Config {
  mode: string;
  entities: number;
  ticks: number;
  snapDir: string;
}

interface TickResult {
  dax: number;
  day: number;
  bonus: number;
}

function parseArgs(argv: string[]): Config {
  let mode = "interp";
  let entities = -1;
  let ticks = -1;
  let snapDir = "";

  for (let i = 1; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === "--mode" && i + 1 < argv.length) {
      mode = argv[++i];
    } else if (arg.startsWith("--mode=")) {
      mode = arg.slice(7);
    } else if (arg === "--entities" && i + 1 < argv.length) {
      entities = Number.parseInt(argv[++i], 10);
    } else if (arg.startsWith("--entities=")) {
      entities = Number.parseInt(arg.slice(11), 10);
    } else if (arg === "--ticks" && i + 1 < argv.length) {
      ticks = Number.parseInt(argv[++i], 10);
    } else if (arg.startsWith("--ticks=")) {
      ticks = Number.parseInt(arg.slice(8), 10);
    } else if (arg === "--snap-dir" && i + 1 < argv.length) {
      snapDir = argv[++i];
    } else if (arg.startsWith("--snap-dir=")) {
      snapDir = arg.slice(11);
    }
  }

  if (
    !Number.isFinite(entities) ||
    entities < 0 ||
    !Number.isFinite(ticks) ||
    ticks < 0 ||
    snapDir.length === 0
  ) {
    console.error(
      "Usage: <bin> [--mode interp|aot] --entities <N> --ticks <T> --snap-dir <dir>",
    );
    process.exit(1);
  }

  return { mode, entities, ticks, snapDir };
}

function initEntities(f32: Float32Array, n: number): void {
  let state = 0x9e3779b9 >>> 0;
  const f32_001 = Math.fround(0.01);
  const f32_002 = Math.fround(0.02);
  const f32_ay = Math.fround(-9.8);

  function next(): number {
    state = (state ^ (state << 13)) >>> 0;
    state = (state ^ (state >>> 17)) >>> 0;
    state = (state ^ (state << 5)) >>> 0;
    return state;
  }

  const len6 = n * 6;
  for (let off = 0; off < len6; off += 6) {
    f32[off] = Math.fround((next() % 10000) * f32_001);
    f32[off + 1] = Math.fround((next() % 10000) * f32_001);
    f32[off + 2] = Math.fround(((next() % 2000) - 1000) * f32_002);
    f32[off + 3] = Math.fround(((next() % 2000) - 1000) * f32_002);
    f32[off + 4] = Math.fround(((next() % 200) - 100) * f32_001);
    f32[off + 5] = f32_ay;
  }
}

function fnv1a32(bytes: Uint8Array): number {
  let h = 2166136261 | 0;
  const len = bytes.length;
  for (let i = 0; i < len; i++) {
    h = Math.imul(h ^ bytes[i], 16777619);
  }
  return h >>> 0;
}

function onTick(
  tick: number,
  q0: number,
  q1: number,
  q2: number,
  q3: number,
  _hashU32: number,
): TickResult {
  const bonus = (q0 > q3 ? q0 - q3 : q3 - q0) + (q1 > q2 ? q1 - q2 : q2 - q1);
  if (tick % 10 === 0) {
    const dax = q0 > q1 ? 0.5 : -0.5;
    const day = q2 > q3 ? 0.25 : -0.25;
    return { dax, day, bonus };
  }
  return { dax: 0.0, day: 0.0, bonus };
}

function percentile(sorted: Float64Array, p: number): number {
  const n = sorted.length;
  if (n === 0) return 0.0;
  const idx = Math.min(n - 1, Math.floor((n - 1) * p));
  return sorted[idx];
}

function main(): void {
  const cfg = parseArgs(process.argv);
  const n = cfg.entities;
  const ticks = cfg.ticks;
  const snapDir = cfg.snapDir;

  fs.mkdirSync(snapDir, { recursive: true });

  const entityByteLen = n * 24;
  const buf = new ArrayBuffer(8 + entityByteLen);
  const snapBytes = new Uint8Array(buf);
  const headerView = new DataView(buf, 0, 8);
  const f32 = new Float32Array(buf, 8, n * 6);
  const entityBytes = new Uint8Array(buf, 8, entityByteLen);

  initEntities(f32, n);

  const dt = 1.0 / 240.0;
  const len6 = n * 6;
  const tickUs = new Float64Array(ticks);

  let totalScore = 0n;
  let finalHash = 0;

  for (let t = 0; t < ticks; t++) {
    const t0 = performance.now();

    let q0 = 0;
    let q1 = 0;
    let q2 = 0;
    let q3 = 0;

    for (let off = 0; off < len6; off += 6) {
      let x = f32[off];
      let y = f32[off + 1];
      let vx = f32[off + 2];
      let vy = f32[off + 3];
      const ax = f32[off + 4];
      const ay = f32[off + 5];

      vx += ax * dt;
      vy += ay * dt;
      x += vx * dt;
      y += vy * dt;

      if (x < 0.0) {
        x = -x;
        vx = -vx * 0.9;
      } else if (x > 100.0) {
        x = 200.0 - x;
        vx = -vx * 0.9;
      }

      if (y < 0.0) {
        y = -y;
        vy = -vy * 0.9;
      } else if (y > 100.0) {
        y = 200.0 - y;
        vy = -vy * 0.9;
      }

      f32[off] = x;
      f32[off + 1] = y;
      f32[off + 2] = vx;
      f32[off + 3] = vy;

      const sx = f32[off];
      const sy = f32[off + 1];
      if (sy >= 50.0) {
        if (sx >= 50.0) q3++;
        else q2++;
      } else {
        if (sx >= 50.0) q1++;
        else q0++;
      }
    }

    const hash = fnv1a32(entityBytes);
    finalHash = hash;

    const res = onTick(t, q0, q1, q2, q3, hash);
    totalScore += BigInt(res.bonus);

    if (res.dax !== 0.0 || res.day !== 0.0) {
      const dax = res.dax;
      const day = res.day;
      for (let off = 0; off < len6; off += 6) {
        f32[off + 4] = f32[off + 4] + dax;
        f32[off + 5] = f32[off + 5] + day;
      }
    }

    const nextTick = t + 1;
    if (nextTick % 200 === 0 || nextTick === ticks) {
      headerView.setUint32(0, nextTick, true);
      headerView.setUint32(4, hash, true);
      fs.writeFileSync(path.join(snapDir, `snap_${nextTick}.bin`), snapBytes);
    }

    tickUs[t] = (performance.now() - t0) * 1000.0;
  }

  let sumUs = 0.0;
  for (let i = 0; i < ticks; i++) {
    sumUs += tickUs[i];
  }
  const meanUs = ticks > 0 ? sumUs / ticks : 0.0;

  tickUs.sort();
  const p50Us = percentile(tickUs, 0.5);
  const p99Us = percentile(tickUs, 0.99);
  const p999Us = percentile(tickUs, 0.999);
  const maxUs = ticks > 0 ? tickUs[ticks - 1] : 0.0;

  const finalHashHex8 = (finalHash >>> 0).toString(16).padStart(8, "0");
  console.log(
    `OK ${finalHashHex8} ${totalScore.toString()} ${meanUs.toFixed(2)} ${p50Us.toFixed(2)} ${p99Us.toFixed(2)} ${p999Us.toFixed(2)} ${maxUs.toFixed(2)}`,
  );
}

main();
