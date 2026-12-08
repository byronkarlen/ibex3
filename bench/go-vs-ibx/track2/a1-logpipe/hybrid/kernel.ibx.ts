import {
  certify,
  decreases,
  ensures,
  f64,
  i32Wrap,
  invariant,
  matchBytesRange,
  requires,
  u32,
  u32Wrap,
  type In,
  type InOut,
  type Value,
  type i32,
} from "@ibex/prelude";
import { fnv1a32 } from "@ibex/std/hash";

const FIELD_KEYS = ["lvl", "svc", "path", "ms"] as const;
const SVC_KEYS = [
  "auth",
  "pay",
  "edge",
  "api",
  "billing",
  "search",
  "media",
  "notify",
] as const;

type ScanStrResult = Value<{
  readonly ok: boolean;
  readonly start: i32;
  readonly end: i32;
  readonly next: i32;
}>;

type ScanI32Result = Value<{
  readonly ok: boolean;
  readonly value: i32;
  readonly next: i32;
}>;

function skipLineWs(buf: In<Uint8Array>, pos: i32, end: i32): i32 {
  requires(0 <= pos && pos <= end && end <= buf.length);
  ensures((r) => pos <= r && r <= end);
  let p: i32 = pos;
  while (p < end) {
    invariant(pos <= p && p <= end);
    decreases(end - p);
    const b: i32 = buf[p];
    if (b === 32 || b === 9 || b === 13) {
      p = p + 1;
    } else {
      break;
    }
  }
  return p;
}

function scanString(buf: In<Uint8Array>, pos: i32, end: i32): ScanStrResult {
  requires(0 <= pos && pos <= end && end <= buf.length);
  if (pos >= end || buf[pos] !== 34) {
    return { ok: false, start: pos, end: pos, next: pos };
  }
  const strStart: i32 = pos + 1;
  let p: i32 = strStart;
  while (p < end) {
    invariant(strStart <= p && p <= end);
    decreases(end - p);
    const b: i32 = buf[p];
    if (b === 34) {
      return { ok: true, start: strStart, end: p, next: p + 1 };
    }
    if (b === 92) {
      if (p + 1 >= end || buf[p + 1] === 10) {
        return { ok: false, start: pos, end: pos, next: pos };
      }
      p = p + 2;
    } else if (b === 10) {
      return { ok: false, start: pos, end: pos, next: pos };
    } else {
      p = p + 1;
    }
  }
  return { ok: false, start: pos, end: pos, next: pos };
}

function scanI32(buf: In<Uint8Array>, pos: i32, end: i32): ScanI32Result {
  requires(0 <= pos && pos <= end && end <= buf.length);
  if (pos >= end) {
    return { ok: false, value: 0, next: pos };
  }
  let p: i32 = pos;
  let neg: boolean = false;
  if (buf[p] === 45) {
    neg = true;
    p = p + 1;
    if (p >= end) {
      return { ok: false, value: 0, next: pos };
    }
  }
  const first: i32 = buf[p];
  if (first < 48 || first > 57) {
    return { ok: false, value: 0, next: pos };
  }
  let acc: u32 = u32Wrap(first - 48);
  const maxDiv10: u32 = u32(214748364);
  const maxLastDigit: u32 = neg ? u32(8) : u32(7);
  p = p + 1;
  while (p < end) {
    invariant(pos < p && p <= end);
    decreases(end - p);
    const b: i32 = buf[p];
    if (b < 48 || b > 57) {
      break;
    }
    const d: u32 = u32Wrap(b - 48);
    if (acc > maxDiv10 || (acc === maxDiv10 && d > maxLastDigit)) {
      return { ok: false, value: 0, next: pos };
    }
    acc = (((Math.imul(i32Wrap(acc), 10) >>> 0) + d) >>> 0);
    p = p + 1;
  }
  if (p < end) {
    const nxt: i32 = buf[p];
    if (nxt === 46 || nxt === 101 || nxt === 69) {
      return { ok: false, value: 0, next: pos };
    }
  }
  const val: i32 = neg ? ((0 - i32Wrap(acc)) | 0) : i32Wrap(acc);
  return { ok: true, value: val, next: p };
}

function skipJsonValue(buf: In<Uint8Array>, pos: i32, end: i32): i32 {
  requires(0 <= pos && pos <= end && end <= buf.length);
  ensures((r) => -1 <= r && r <= end);
  if (pos >= end) {
    return -1;
  }
  const b0: i32 = buf[pos];
  if (b0 === 34) {
    const sr = scanString(buf, pos, end);
    if (!sr.ok || sr.next <= pos || sr.next > end) {
      return -1;
    }
    return sr.next;
  }
  if (b0 === 45 || (b0 >= 48 && b0 <= 57)) {
    let p: i32 = pos + 1;
    if (b0 === 45) {
      if (p >= end || buf[p] < 48 || buf[p] > 57) {
        return -1;
      }
      p = p + 1;
    }
    while (p < end) {
      invariant(pos < p && p <= end);
      decreases(end - p);
      const c: i32 = buf[p];
      if (
        (c >= 48 && c <= 57) ||
        c === 46 ||
        c === 101 ||
        c === 69 ||
        c === 43 ||
        c === 45
      ) {
        p = p + 1;
      } else {
        break;
      }
    }
    return p;
  }
  if (b0 === 116) {
    if (end >= 4 && pos <= end - 4) {
      if (matchBytesRange(buf, pos, pos + 4, ["true"] as const) === 0) {
        return pos + 4;
      }
    }
    return -1;
  }
  if (b0 === 102) {
    if (end >= 5 && pos <= end - 5) {
      if (matchBytesRange(buf, pos, pos + 5, ["false"] as const) === 0) {
        return pos + 5;
      }
    }
    return -1;
  }
  if (b0 === 110) {
    if (end >= 4 && pos <= end - 4) {
      if (matchBytesRange(buf, pos, pos + 4, ["null"] as const) === 0) {
        return pos + 4;
      }
    }
    return -1;
  }
  if (b0 === 123 || b0 === 91) {
    let depth: i32 = 1;
    let p: i32 = pos + 1;
    while (p < end && depth > 0) {
      invariant(pos < p && p <= end && depth >= 0);
      decreases(end - p);
      const c: i32 = buf[p];
      if (c === 10) {
        return -1;
      }
      if (c === 34) {
        const sr = scanString(buf, p, end);
        if (!sr.ok || sr.next <= p || sr.next > end) {
          return -1;
        }
        p = sr.next;
      } else if (c === 123 || c === 91) {
        depth = ((depth + 1) | 0);
        if (depth <= 0) {
          return -1;
        }
        p = p + 1;
      } else if (c === 125 || c === 93) {
        depth = ((depth - 1) | 0);
        p = p + 1;
      } else {
        p = p + 1;
      }
    }
    if (depth === 0) {
      return p;
    }
    return -1;
  }
  return -1;
}

function classifySvc(buf: In<Uint8Array>, start: i32, end: i32): i32 {
  requires(0 <= start && start <= end && end <= buf.length);
  ensures((r) => 0 <= r && r <= 8);
  const idx: i32 = matchBytesRange(buf, start, end, SVC_KEYS);
  return idx >= 0 ? idx : 8;
}

function classifyPath(buf: In<Uint8Array>, start: i32, end: i32): i32 {
  requires(0 <= start && start <= end && end <= buf.length);
  ensures((r) => 0 <= r && r <= 3);
  const len: i32 = end - start;
  if (len === 7) {
    if (matchBytesRange(buf, start, end, ["/health"] as const) === 0) {
      return 0;
    }
    return 3;
  }
  if (len >= 11) {
    if (matchBytesRange(buf, start, start + 11, ["/api/users/"] as const) === 0) {
      return 1;
    }
    if (len >= 12) {
      if (matchBytesRange(buf, start, start + 12, ["/api/orders/"] as const) === 0) {
        return 2;
      }
    }
  }
  return 3;
}

function parseLineSinglePass(
  buf: In<Uint8Array>,
  start: i32,
  end: i32,
  totals: InOut<Int32Array>,
  buckets: InOut<Int32Array>,
  counts: InOut<Int32Array>,
  errCounts: InOut<Int32Array>,
  slowCounts: InOut<Int32Array>,
  maxMs: InOut<Int32Array>,
  totalMs: InOut<Float64Array>,
): i32 {
  requires(0 <= start && start < end && end <= buf.length);
  requires(totals.length >= 2);
  requires(buckets.length >= 4);
  requires(counts.length >= 9);
  requires(errCounts.length >= 9);
  requires(slowCounts.length >= 9);
  requires(maxMs.length >= 9);
  requires(totalMs.length >= 9);
  ensures((r) => -1 <= r && r <= end);

  const p0: i32 = skipLineWs(buf, start, end);
  if (p0 >= end) {
    return end;
  }
  if (buf[p0] === 10) {
    return p0 + 1;
  }
  if (buf[p0] !== 123) {
    return -1;
  }
  let p: i32 = skipLineWs(buf, p0 + 1, end);
  if (p >= end || buf[p] === 125) {
    return -1;
  }

  let seen: i32 = 0;
  let lvl: i32 = 0;
  let svcIdx: i32 = 8;
  let bucket: i32 = 3;
  let ms: i32 = 0;
  let lineNext: i32 = -1;

  while (p < end) {
    invariant(0 <= p && p <= end);
    invariant(0 <= svcIdx && svcIdx <= 8);
    invariant(0 <= bucket && bucket <= 3);
    invariant(-1 <= lineNext && lineNext <= end);
    decreases(end - p);

    if (buf[p] !== 34) {
      return -1;
    }
    const kr = scanString(buf, p, end);
    if (!kr.ok || kr.start < 0 || kr.start > kr.end || kr.end > end || kr.next <= p || kr.next > end) {
      return -1;
    }
    const keyId: i32 = matchBytesRange(buf, kr.start, kr.end, FIELD_KEYS);
    const pColon: i32 = skipLineWs(buf, kr.next, end);
    if (pColon >= end || buf[pColon] !== 58) {
      return -1;
    }
    const pVal: i32 = skipLineWs(buf, pColon + 1, end);
    if (pVal >= end) {
      return -1;
    }

    let pAfterVal: i32 = pVal;
    if (keyId === 0) {
      const ir = scanI32(buf, pVal, end);
      if (!ir.ok || ir.next <= pVal || ir.next > end) {
        return -1;
      }
      lvl = ir.value;
      seen = seen | 1;
      pAfterVal = ir.next;
    } else if (keyId === 1) {
      const vr = scanString(buf, pVal, end);
      if (!vr.ok || vr.start < 0 || vr.start > vr.end || vr.end > end || vr.next <= pVal || vr.next > end) {
        return -1;
      }
      svcIdx = classifySvc(buf, vr.start, vr.end);
      seen = seen | 2;
      pAfterVal = vr.next;
    } else if (keyId === 2) {
      const vr = scanString(buf, pVal, end);
      if (!vr.ok || vr.start < 0 || vr.start > vr.end || vr.end > end || vr.next <= pVal || vr.next > end) {
        return -1;
      }
      bucket = classifyPath(buf, vr.start, vr.end);
      seen = seen | 4;
      pAfterVal = vr.next;
    } else if (keyId === 3) {
      const ir = scanI32(buf, pVal, end);
      if (!ir.ok || ir.next <= pVal || ir.next > end) {
        return -1;
      }
      ms = ir.value;
      seen = seen | 8;
      pAfterVal = ir.next;
    } else {
      const skipped: i32 = skipJsonValue(buf, pVal, end);
      if (skipped <= pVal || skipped > end) {
        return -1;
      }
      pAfterVal = skipped;
    }

    const pSep: i32 = skipLineWs(buf, pAfterVal, end);
    if (pSep >= end) {
      return -1;
    }
    const sep: i32 = buf[pSep];
    if (sep === 44) {
      const pNext: i32 = skipLineWs(buf, pSep + 1, end);
      if (pNext <= p || pNext >= end) {
        return -1;
      }
      p = pNext;
    } else if (sep === 125) {
      const pTrail: i32 = skipLineWs(buf, pSep + 1, end);
      if (pTrail >= end) {
        lineNext = end;
      } else if (buf[pTrail] === 10) {
        lineNext = pTrail + 1;
      } else {
        return -1;
      }
      break;
    } else {
      return -1;
    }
  }

  if (lineNext < 0) {
    return -1;
  }
  if (seen === 15) {
    totals[0] = ((totals[0] + 1) | 0);
    buckets[bucket] = ((buckets[bucket] + 1) | 0);
    counts[svcIdx] = ((counts[svcIdx] + 1) | 0);
    if (lvl >= 3) {
      totals[1] = ((totals[1] + 1) | 0);
      errCounts[svcIdx] = ((errCounts[svcIdx] + 1) | 0);
    }
    if (ms >= 100) {
      slowCounts[svcIdx] = ((slowCounts[svcIdx] + 1) | 0);
    }
    totalMs[svcIdx] = totalMs[svcIdx] + f64(ms);
    if (ms > maxMs[svcIdx]) {
      maxMs[svcIdx] = ms;
    }
  }
  return lineNext;
}

export function ingestLogs(
  buf: In<Uint8Array>,
  totals: InOut<Int32Array>,
  buckets: InOut<Int32Array>,
  counts: InOut<Int32Array>,
  errCounts: InOut<Int32Array>,
  slowCounts: InOut<Int32Array>,
  maxMs: InOut<Int32Array>,
  totalMs: InOut<Float64Array>,
): i32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires(totals.length >= 2);
  requires(buckets.length >= 4);
  requires(counts.length >= 9);
  requires(errCounts.length >= 9);
  requires(slowCounts.length >= 9);
  requires(maxMs.length >= 9);
  requires(totalMs.length >= 9);

  const len: i32 = buf.length;
  let pos: i32 = 0;
  while (pos < len) {
    invariant(0 <= pos && pos <= len);
    decreases(len - pos);

    const nextPos: i32 = parseLineSinglePass(
      buf,
      pos,
      len,
      totals,
      buckets,
      counts,
      errCounts,
      slowCounts,
      maxMs,
      totalMs,
    );
    if (nextPos > pos && nextPos <= len) {
      pos = nextPos;
    } else {
      let lineEnd: i32 = pos;
      while (lineEnd < len && buf[lineEnd] !== 10) {
        invariant(pos <= lineEnd && lineEnd <= len);
        decreases(len - lineEnd);
        lineEnd = lineEnd + 1;
      }
      pos = lineEnd < len ? lineEnd + 1 : len;
    }
  }

  return totals[0];
}

export function hashBytes(buf: In<Uint8Array>): u32 {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  return fnv1a32(buf, 0, buf.length);
}
