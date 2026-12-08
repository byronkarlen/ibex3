const SVC_NAMES: string[] = [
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

interface AggStats {
  totalLines: number;
  errLines: number;
  buckets: number[];
  counts: number[];
  errCounts: number[];
  slowCounts: number[];
  totalMs: number[];
  maxMs: number[];
}

interface ReportOutput {
  alertScoreSum: number;
  json: string;
}

function evalAlert(
  svcName: string,
  count: number,
  errCount: number,
  slowCount: number,
  totalMs: number,
  maxMs: number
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
  let severity = "ok";
  if (score >= 400) {
    severity = "crit";
  } else if (score >= 150) {
    severity = "warn";
  }
  return { severity: severity, score: score };
}

function buildReport(stats: AggStats): ReportOutput {
  let alertScoreSum = 0;
  let servicesJson = "";
  for (let i = 0; i < 9; i++) {
    const svc = SVC_NAMES[i];
    const count = stats.counts[i];
    const errCount = stats.errCounts[i];
    const slowCount = stats.slowCounts[i];
    const totalMs = stats.totalMs[i];
    const maxMs = stats.maxMs[i];
    const alert = evalAlert(svc, count, errCount, slowCount, totalMs, maxMs);
    alertScoreSum += alert.score;
    if (i > 0) {
      servicesJson += ",";
    }
    servicesJson +=
      '{"svc":"' +
      svc +
      '","count":' +
      count +
      ',"errCount":' +
      errCount +
      ',"slowCount":' +
      slowCount +
      ',"maxMs":' +
      maxMs +
      ',"severity":"' +
      alert.severity +
      '","score":' +
      alert.score +
      "}";
  }
  const json =
    '{"totalLines":' +
    stats.totalLines +
    ',"errLines":' +
    stats.errLines +
    ',"buckets":[' +
    stats.buckets[0] +
    "," +
    stats.buckets[1] +
    "," +
    stats.buckets[2] +
    "," +
    stats.buckets[3] +
    '],"alertScoreSum":' +
    alertScoreSum +
    ',"services":[' +
    servicesJson +
    "]}";
  return { alertScoreSum: alertScoreSum, json: json };
}
