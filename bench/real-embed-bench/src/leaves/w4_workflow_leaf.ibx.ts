// Migration #2: Async Agent / Tool Orchestration (`bench/real-embed-bench/src/w4_async.ts`).
// Zero-allocation `v0.17` `function*` sans-I/O state machine with caller-owned `Uint8Array` frame
// (checkpointable/serializable mid-turn!) and re-borrowed `ordersBuf` across `yield` points.

type ToolReq = Value<{
  readonly op: i32; // 1 = fetchUser, 2 = fetchRound2 (orders+prefs+quota), 3 = riskCheck
  readonly arg0: i32;
  readonly arg1: i32;
  readonly amount: f64;
}>;

type ToolReply = Value<{
  readonly flagged: i32;
  readonly tier: i32;
  readonly quota: i32;
  readonly valF64: f64;
}>;

type PlanDone = Value<{
  readonly approved_count: u32;
  readonly total_score: f64;
  readonly remaining_quota: i32;
  readonly status_code: i32; // 0 = blocked, 1 = approved, 2 = review
}>;

const OP_FETCH_USER: i32 = 1;
const OP_FETCH_ROUND2: i32 = 2;
const OP_RISK_CHECK: i32 = 3;

export function* runWorkflowSm(
  uidNum: i32,
  ordersBuf: In<Uint8Array>,
): Generator<ToolReq, PlanDone, ToolReply> {
  certify("no-alloc", "bounds-eliminated", "no-trap", "step-bounded", "bit-exact");
  requires(ordersBuf.length >= 64);

  // Round 1: fetch user identity
  const userRep: ToolReply = yield {
    op: OP_FETCH_USER,
    arg0: uidNum,
    arg1: 0,
    amount: 0.0,
  };
  if (userRep.flagged !== 0) {
    return {
      approved_count: u32(0),
      total_score: 0.0,
      remaining_quota: 0,
      status_code: 0,
    };
  }

  // Round 2: parallel fan-out (host fills 4 x 16B OrderRec rows in `ordersBuf` + prefs + quota)
  const r2: ToolReply = yield {
    op: OP_FETCH_ROUND2,
    arg0: uidNum,
    arg1: userRep.tier,
    amount: 4.0,
  };
  const maxAuto: f64 = r2.valF64;
  const quota: i32 = r2.quota;

  // Round 3: per-order scoring — inner yield-free scan handles cached SKUs (0=basic, 2=pro)
  // without suspending; outer loop yields `OP_RISK_CHECK` only on cache misses!
  let total: f64 = 0.0;
  let approved: i32 = 0;
  let idx: i32 = 0;
  for (let step: i32 = 0; step < 4; step++) {
    let missSku: i32 = 0;
    let missAmt: f64 = 0.0;
    for (let scan: i32 = 0; scan < 4; scan++) {
      if (idx < 0 || idx >= 4) break;
      const off: i32 = (idx * 16) | 0;
      const skuId: i32 = i32Wrap(readU32LE(ordersBuf, off));
      const amt: f64 = readF64LE(ordersBuf, (off + 8) | 0);
      if (skuId === 0 || skuId === 2) {
        const risk: f64 = skuId === 0 ? 0.05 : 0.12;
        const base: f64 = amt * (1.0 - risk);
        const sc: f64 = amt <= maxAuto ? base * 1.1 : base * 0.85;
        total += sc;
        if (amt <= maxAuto && sc > 10.0) {
          approved = (approved + 1) | 0;
        }
        idx = (idx + 1) | 0;
      } else {
        missSku = skuId;
        missAmt = amt;
        break;
      }
    }
    if (idx < 0 || idx >= 4) break;
    const riskRep: ToolReply = yield {
      op: OP_RISK_CHECK,
      arg0: missSku,
      arg1: idx,
      amount: missAmt,
    };
    const mBase: f64 = missAmt * (1.0 - riskRep.valF64);
    const mSc: f64 = missAmt <= maxAuto ? mBase * 1.1 : mBase * 0.85;
    total += mSc;
    if (missAmt <= maxAuto && mSc > 10.0) {
      approved = (approved + 1) | 0;
    }
    idx = (idx + 1) | 0;
  }

  const rounded: f64 = Math.floor(total * 100.0 + 0.5) / 100.0;
  return {
    approved_count: u32Wrap(approved),
    total_score: rounded,
    remaining_quota: (quota - approved) | 0,
    status_code: approved > 0 ? 1 : 2,
  };
}
