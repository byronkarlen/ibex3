import { readFileSync, writeFileSync } from "node:fs";
import process from "node:process";

const SERVICE_NAMES: string[] = [
  "auth",
  "pay",
  "edge",
  "api",
  "billing",
  "search",
  "media",
  "notify",
  "other",
];

interface AlertResult {
  severity: string;
  score: number;
}

function svcIndex(svc: string): number {
  switch (svc) {
    case "auth":
      return 0;
    case "pay":
      return 1;
    case "edge":
      return 2;
    case "api":
      return 3;
    case "billing":
      return 4;
    case "search":
      return 5;
    case "media":
      return 6;
    case "notify":
      return 7;
    default:
      return 8;
  }
}

function routeBucket(path: string): number {
  if (path === "/health") return 0;
  if (path.startsWith("/api/users/")) return 1;
  if (path.startsWith("/api/orders/")) return 2;
  return 3;
}

function evalAlert(
  _svcName: string,
  count: number,
  errCount: number,
  slowCount: number,
  totalMs: number,
  maxMs: number,
): AlertResult {
  if (count === 0) {
    return { severity: "ok", score: 0 };
  }
  const errPermille = Math.floor((errCount * 1000) / count);
  const slowPermille = Math.floor((slowCount * 1000) / count);
  const avgMs = Math.floor(totalMs / count);
  const score =
    errPermille * 3 +
    slowPermille +
    (maxMs > 200 ? 50 : 0) +
    (avgMs > 80 ? 25 : 0);
  const severity = score >= 400 ? "crit" : score >= 150 ? "warn" : "ok";
  return { severity, score };
}

function fnv1a32Hex(s: string): string {
  let h = 2166136261;
  for (let i = 0; i < s.length; i++) {
    h ^= s.charCodeAt(i);
    h = (h + (h << 1) + (h << 4) + (h << 7) + (h << 8) + (h << 24)) >>> 0;
  }
  return h.toString(16).padStart(8, "0");
}

function parseArgs(argv: string[]): [string, string] {
  const pos: string[] = [];
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === "--mode") {
      i++;
      continue;
    }
    if (arg.startsWith("--mode=")) {
      continue;
    }
    pos.push(arg);
  }
  if (pos.length < 2) {
    console.error("Usage: logpipe [--mode interp|aot] <input.ndjson> <out.json>");
    process.exit(1);
  }
  return [pos[0], pos[1]];
}

function main(): void {
  const [inputPath, outPath] = parseArgs(process.argv.slice(2));

  const t0 = performance.now();

  const text = readFileSync(inputPath, "utf8");
  const lines = text.split("\n");

  let totalLines = 0;
  let errLines = 0;
  const buckets: number[] = [0, 0, 0, 0];
  const counts: number[] = [0, 0, 0, 0, 0, 0, 0, 0, 0];
  const errCounts: number[] = [0, 0, 0, 0, 0, 0, 0, 0, 0];
  const slowCounts: number[] = [0, 0, 0, 0, 0, 0, 0, 0, 0];
  const totalMsArr: number[] = [0, 0, 0, 0, 0, 0, 0, 0, 0];
  const maxMsArr: number[] = [0, 0, 0, 0, 0, 0, 0, 0, 0];

  for (let i = 0; i < lines.length; i++) {
    const raw = lines[i];
    if (raw.length === 0) continue;
    const line = raw.charCodeAt(0) === 123 ? raw : raw.trim();
    if (line.length === 0) continue;

    let obj: Record<string, unknown> | null = null;
    try {
      obj = JSON.parse(line);
    } catch {
      continue;
    }
    if (obj === null || typeof obj !== "object") continue;

    const lvl = obj.lvl;
    const svc = obj.svc;
    const path = obj.path;
    const ms = obj.ms;
    if (
      typeof lvl !== "number" ||
      typeof svc !== "string" ||
      typeof path !== "string" ||
      typeof ms !== "number"
    ) {
      continue;
    }

    const idx = svcIndex(svc);
    const b = routeBucket(path);

    totalLines++;
    buckets[b]++;
    counts[idx]++;
    if (lvl >= 3) {
      errCounts[idx]++;
      errLines++;
    }
    if (ms >= 100) {
      slowCounts[idx]++;
    }
    totalMsArr[idx] += ms;
    if (ms > maxMsArr[idx]) {
      maxMsArr[idx] = ms;
    }
  }

  let alertScoreSum = 0;
  let servicesJson = "";
  for (let i = 0; i < 9; i++) {
    const svc = SERVICE_NAMES[i];
    const count = counts[i];
    const errCount = errCounts[i];
    const slowCount = slowCounts[i];
    const totalMs = totalMsArr[i];
    const maxMs = maxMsArr[i];
    const alert = evalAlert(svc, count, errCount, slowCount, totalMs, maxMs);
    alertScoreSum += alert.score;
    if (i > 0) servicesJson += ",";
    servicesJson +=
      `{"svc":"${svc}","count":${count},"errCount":${errCount},"slowCount":${slowCount},"maxMs":${maxMs},"severity":"${alert.severity}","score":${alert.score}}`;
  }

  const outJson =
    `{"totalLines":${totalLines},"errLines":${errLines},"buckets":[${buckets[0]},${buckets[1]},${buckets[2]},${buckets[3]}],"alertScoreSum":${alertScoreSum},"services":[${servicesJson}]}`;

  writeFileSync(outPath, outJson, "utf8");

  const execMs = performance.now() - t0;
  const outHash = fnv1a32Hex(outJson);

  console.log(
    `OK ${totalLines} ${errLines} ${alertScoreSum} ${outHash} ${execMs.toFixed(2)}`,
  );
}

main();
