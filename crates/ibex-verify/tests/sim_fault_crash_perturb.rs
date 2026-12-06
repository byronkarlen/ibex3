//! Integration tests for `LLP 0018.002` (host-schedule DST race detection + shrinking,
//! invariant-driven fault-site sweep, unified crash-at-commit & v1->v2 OTA upgrade rehearsal,
//! Pure/Read honesty, calendar perturbation & temporal protocol predicates).

use ibex_verify::verify_rt::{
    EffectClass, JsonValue, PendingAsyncSpec, ReplayValue, ToolMeta, ToolOutcome, ToolRegistry,
};
use ibex_verify::*;
use std::sync::{Arc, Mutex};

#[derive(Clone)]
struct BankRaceModel {
    balance: Arc<Mutex<i64>>,
}

impl BankRaceModel {
    fn new(initial: i64) -> Self {
        Self {
            balance: Arc::new(Mutex::new(initial)),
        }
    }
}

impl HostModel for BankRaceModel {
    fn clone_box(&self) -> Box<dyn HostModel> {
        let cur = *self.balance.lock().unwrap();
        Box::new(Self::new(cur))
    }

    fn register_tools(&self, registry: &mut ToolRegistry) -> Result<(), String> {
        let b1 = Arc::clone(&self.balance);
        let mut m1 = ToolMeta::new(
            "fetch_bonus",
            "async fetch bonus",
            JsonValue::object([("type", JsonValue::String("object".into()))]),
        );
        m1.is_async = true;
        m1.effect = EffectClass::Read;
        registry.register(
            m1,
            Arc::new(move |_vm, _args| {
                drop(b1.lock().unwrap());
                Ok(ToolOutcome::PendingAsync(PendingAsyncSpec::Local {
                    delay_ms: 10,
                    outcome: Ok(ReplayValue::NumberBits(50.0f64.to_bits())),
                }))
            }),
        )?;

        let b2 = Arc::clone(&self.balance);
        let mut m2 = ToolMeta::new(
            "fetch_fee",
            "async fetch fee",
            JsonValue::object([("type", JsonValue::String("object".into()))]),
        );
        m2.is_async = true;
        m2.effect = EffectClass::Read;
        registry.register(
            m2,
            Arc::new(move |_vm, _args| {
                drop(b2.lock().unwrap());
                Ok(ToolOutcome::PendingAsync(PendingAsyncSpec::Local {
                    delay_ms: 20,
                    outcome: Ok(ReplayValue::NumberBits(120.0f64.to_bits())),
                }))
            }),
        )?;

        let b3 = Arc::clone(&self.balance);
        let mut m3 = ToolMeta::new(
            "set_balance",
            "write balance",
            JsonValue::object([("type", JsonValue::String("object".into()))]),
        );
        m3.effect = EffectClass::Effect;
        registry.register(
            m3,
            Arc::new(move |_vm, args| {
                let v = args.get("amount").and_then(JsonValue::as_f64).unwrap_or(0.0) as i64;
                *b3.lock().unwrap() = v;
                Ok(ToolOutcome::Sync(JsonValue::Number(v as f64)))
            }),
        )?;
        Ok(())
    }

    fn state_snapshot(&self) -> ReplayValue {
        ReplayValue::NumberBits((*self.balance.lock().unwrap() as f64).to_bits())
    }
}

#[test]
fn host_schedule_explorer_detects_promise_all_race_and_shrinks() {
    // Under FIFO (bonus settles at 10ms, fee at 20ms): 100 + 50 = 150 >= 120 -> balance = 30 (OK!).
    // Under reordered settlement (fee settles first): 100 - 120 = -20 -> overdraft invariant violated!
    let src = r#"
export async function processAccount() {
  let bal = 100;
  let minSeen = bal;
  const pBonus = tools.fetch_bonus({}).then((b: number) => {
    bal += b;
    if (bal < minSeen) minSeen = bal;
  });
  const pFee = tools.fetch_fee({}).then((f: number) => {
    bal -= f;
    if (bal < minSeen) minSeen = bal;
  });
  await Promise.all([pBonus, pFee]);
  tools.set_balance({ amount: minSeen });
  return minSeen;
}
"#;
    let world = TestWorld::new(
        CodeSpec::module(src, "race.ts", "processAccount", vec![]),
        Box::new(BankRaceModel::new(100)),
        HostConfig::default(),
    )
    .unwrap();

    // Baseline FIFO passes!
    let base = world.run_trial().unwrap();
    assert!(base.report.ok);
    assert_eq!(
        base.report.result_replay,
        Some(ReplayValue::NumberBits(30.0f64.to_bits()))
    );

    // Exhaustive explorer discovers [fetch_fee, fetch_bonus] overdraft!
    let rep = HostScheduleExplorer::explore(
        &world,
        &ScheduleExploreConfig::default(),
        &[],
        Some(&|rec| {
            if let Some(ReplayValue::NumberBits(b)) = rec.report.result_replay
                && f64::from_bits(b) < 0.0
            {
                return Err(format!("account overdrafted to {}", f64::from_bits(b)));
            }
            Ok(())
        }),
    )
    .unwrap();

    assert!(rep.schedules_explored >= 2);
    assert!(rep.findings.iter().any(|f| f.code == "SIM_INVARIANT_VIOLATED"));
    let min_script = rep.minimal_script.expect("expected shrunk HostScript");
    assert!(
        min_script.settle_priority.len() <= 2,
        "expected shrunk priority, got {:?}",
        min_script.settle_priority
    );
}

#[test]
fn fault_sweep_conservation_invariant_and_info_only_without_invariant() {
    let kv = KvHostModel::with_entries([
        ("alice".into(), JsonValue::Number(100.0)),
        ("bob".into(), JsonValue::Number(100.0)),
    ]);

    // 1. Buggy transfer without rollback: fault on 2nd kv_put loses 40!
    let buggy = r#"
export function transfer() {
  const a = tools.kv_get({ key: "alice" });
  const b = tools.kv_get({ key: "bob" });
  tools.kv_put({ key: "alice", value: a - 40 });
  tools.kv_put({ key: "bob", value: b + 40 });
  return true;
}
"#;
    let w_bug = TestWorld::new(
        CodeSpec::module(buggy, "xfer.ts", "transfer", vec![]),
        Box::new(kv.clone()),
        HostConfig::default(),
    )
    .unwrap();
    let conservation = |_init: &ReplayValue, after: &ReplayValue, _rec: &TurnRecord| {
        if let ReplayValue::Object(entries) = after {
            let a = entries
                .iter()
                .find(|(k, _)| k == "alice")
                .and_then(|(_, v)| match v {
                    ReplayValue::NumberBits(b) => Some(f64::from_bits(*b)),
                    _ => None,
                })
                .unwrap_or(0.0);
            let b = entries
                .iter()
                .find(|(k, _)| k == "bob")
                .and_then(|(_, v)| match v {
                    ReplayValue::NumberBits(b) => Some(f64::from_bits(*b)),
                    _ => None,
                })
                .unwrap_or(0.0);
            if (a + b - 200.0).abs() > 1e-6 {
                return Err(format!("conservation broken: alice={a} + bob={b} != 200"));
            }
        }
        Ok(())
    };
    let rep_bug = run_fault_sweep(&w_bug, &FaultSweepConfig::default(), Some(&conservation)).unwrap();
    assert!(
        rep_bug
            .findings
            .iter()
            .any(|f| f.code == "FAULT_INVARIANT_VIOLATED" && f.severity == Severity::Error),
        "expected FAULT_INVARIANT_VIOLATED in {:?}",
        rep_bug.findings
    );

    // 2. Without an explicit invariant, intermediate state (e.g. valid failure audit log) emits Info ONLY!
    let rep_no_inv = run_fault_sweep(&w_bug, &FaultSweepConfig::default(), None).unwrap();
    assert!(
        !rep_no_inv
            .findings
            .iter()
            .any(|f| f.severity == Severity::Error),
        "must not emit false Error without invariant: {:?}",
        rep_no_inv.findings
    );
    assert!(
        rep_no_inv
            .findings
            .iter()
            .any(|f| f.code == "FAULT_UNCLASSIFIED_STATE_DIFF" && f.severity == Severity::Info)
    );

    // 3. Fixed transfer with rollback passes conservation invariant at EVERY fault site!
    let fixed = r#"
export function transfer() {
  const a = tools.kv_get({ key: "alice" });
  const b = tools.kv_get({ key: "bob" });
  tools.kv_put({ key: "alice", value: a - 40 });
  try {
    tools.kv_put({ key: "bob", value: b + 40 });
  } catch (e) {
    tools.kv_put({ key: "alice", value: a });
    throw e;
  }
  return true;
}
"#;
    let w_fix = TestWorld::new(
        CodeSpec::module(fixed, "xfer_fix.ts", "transfer", vec![]),
        Box::new(kv),
        HostConfig::default(),
    )
    .unwrap();
    let rep_fix = run_fault_sweep(&w_fix, &FaultSweepConfig::default(), Some(&conservation)).unwrap();
    assert!(
        rep_fix.findings.is_empty(),
        "fixed rollback should have 0 findings, got {:?}",
        rep_fix.findings
    );
}

#[test]
fn crash_at_commit_skips_catch_and_finally_and_catches_non_idempotent_upgrade() {
    // 1. Prove NEITHER catch NOR finally runs after crash commit #1!
    let catch_finally_src = r#"
export function doCommit() {
  try {
    tools.kv_put({ key: "k1", value: "committed" });
    tools.kv_put({ key: "k2", value: "after_crash_unreachable" });
  } catch (_e) {
    tools.kv_put({ key: "catch_ran", value: true });
  } finally {
    tools.kv_put({ key: "finally_ran", value: true });
  }
}
"#;
    let w_cf = TestWorld::new(
        CodeSpec::module(catch_finally_src, "cf.ts", "doCommit", vec![]),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    let mut pol = ibex_verify::verify_rt::FifoSchedulePolicy;
    let crash_rec = w_cf
        .run_trial_with_options(
            TrialOptions {
                crash_after_commit: Some(1),
                ..TrialOptions::default()
            },
            &mut pol,
        )
        .unwrap();
    assert_eq!(crash_rec.crashed_at_commit, Some(1));
    assert_eq!(
        crash_rec.host_state,
        ReplayValue::Object(vec![("k1".into(), ReplayValue::String("committed".into()))]),
        "neither catch nor finally may run after crash commit #1!"
    );

    // 2. Single-version crash-restart: non-idempotent increment fails, idempotent upsert passes!
    let non_idem = r#"
export function run() {
  const cur = tools.kv_get({ key: "count" }) ?? 0;
  tools.kv_put({ key: "count", value: cur + 1 });
  tools.kv_put({ key: "done", value: true });
}
"#;
    let w_non_idem = TestWorld::new(
        CodeSpec::module(non_idem, "ni.ts", "run", vec![]),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    let rep_ni = run_crash_restart(&w_non_idem, &CrashRestartConfig::idempotent(), None).unwrap();
    assert!(
        rep_ni
            .findings
            .iter()
            .any(|f| f.code == "CRASH_NON_IDEMPOTENT_RETRY"),
        "expected CRASH_NON_IDEMPOTENT_RETRY"
    );

    let idem = r#"
export function run() {
  tools.kv_put({ key: "profile", value: "v1" });
  tools.kv_put({ key: "done", value: true });
}
"#;
    let w_idem = TestWorld::new(
        CodeSpec::module(idem, "id.ts", "run", vec![]),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    let rep_id = run_crash_restart(&w_idem, &CrashRestartConfig::idempotent(), None).unwrap();
    assert!(rep_id.findings.is_empty(), "got {:?}", rep_id.findings);

    // 3. v1 -> v2 OTA Upgrade Rehearsal: delete-old-before-write-new FAILS at commit #1;
    //    write-new-then-delete-old PASSES all crash cuts!
    let v1_setup = r#"
export function setup() {
  tools.kv_put({ key: "user_v1", value: "alice@example.com" });
}
"#;
    let v2_buggy = r#"
export function migrate() {
  const email = tools.kv_get({ key: "user_v1" });
  if (email !== null) {
    tools.kv_delete({ key: "user_v1" }); // Commit #1: crashing here loses email forever!
    tools.kv_put({ key: "user_v2", value: email });
  }
}
"#;
    let v2_safe = r#"
export function migrate() {
  const email = tools.kv_get({ key: "user_v1" });
  if (email !== null) {
    tools.kv_put({ key: "user_v2", value: email }); // Commit #1: durable before delete!
    tools.kv_delete({ key: "user_v1" });
  }
}
"#;
    let w_v1 = TestWorld::new(
        CodeSpec::module(v1_setup, "v1.ts", "setup", vec![]),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    let w_v2_bug = TestWorld::new(
        CodeSpec::module(v2_buggy, "v2_bug.ts", "migrate", vec![]),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    let rep_up_bug =
        run_upgrade_rehearsal(&w_v1, &w_v2_bug, &UpgradeRehearsalConfig::default()).unwrap();
    assert!(
        rep_up_bug
            .findings
            .iter()
            .any(|f| f.code == "UPGRADE_NON_IDEMPOTENT_MIGRATION"),
        "expected UPGRADE_NON_IDEMPOTENT_MIGRATION"
    );

    let w_v2_safe = TestWorld::new(
        CodeSpec::module(v2_safe, "v2_safe.ts", "migrate", vec![]),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    let rep_up_safe =
        run_upgrade_rehearsal(&w_v1, &w_v2_safe, &UpgradeRehearsalConfig::default()).unwrap();
    assert!(
        rep_up_safe.findings.is_empty(),
        "safe upgrade should pass all cuts: {:?}",
        rep_up_safe.findings
    );
}

#[test]
fn perturbation_honesty_and_protocol_rules() {
    // 1. Calendar month-end bug caught on 2026-01-31 with ClockRead index!
    let cal_src = r#"
export function nextMonthDay(): number {
  const d = new Date(Date.now());
  const m = d.getUTCMonth();
  d.setUTCMonth(m + 1);
  // Naive assumption: month always increments by 1 (broken on Jan 31 -> Mar 3!)
  return d.getUTCMonth() === (m + 1) % 12 ? 1 : 0;
}
"#;
    let w_cal = TestWorld::new(
        CodeSpec::module(cal_src, "cal.ts", "nextMonthDay", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let p_rep = run_perturbation_sweep(&w_cal, &PerturbationConfig::default()).unwrap();
    let dep = p_rep
        .findings
        .iter()
        .find(|f| f.code == "HIDDEN_INPUT_DEPENDENCE")
        .expect("expected HIDDEN_INPUT_DEPENDENCE on month-end");
    assert!(
        dep.details
            .get("clockReads")
            .and_then(JsonValue::as_array)
            .is_some_and(|a| !a.is_empty()),
        "expected preceding ClockRead indices in details: {:?}",
        dep.details
    );

    // 2. Pure & Read-only honesty checks
    let pure_ok = TestWorld::new(
        CodeSpec::module("export function f() { return 42; }", "ok.ts", "f", vec![]),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    assert!(check_pure_honesty(&pure_ok).unwrap().is_empty());
    assert!(check_read_only_honesty(&pure_ok).unwrap().is_empty());

    let impure = TestWorld::new(
        CodeSpec::module(
            r#"export function f() { tools.kv_put({ key: "x", value: 1 }); return Math.random(); }"#,
            "bad.ts",
            "f",
            vec![],
        ),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    assert!(!check_pure_honesty(&impure).unwrap().is_empty());
    assert!(!check_read_only_honesty(&impure).unwrap().is_empty());

    // 3. Cleanly rejecting async function does NOT emit false-positive HYGIENE_UNHANDLED_REJECTION!
    let w_async_rej = TestWorld::new(
        CodeSpec::module(
            r#"export async function f() { throw new Error("expected"); }"#,
            "arej.ts",
            "f",
            vec![],
        ),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rej_rec = w_async_rej.run_trial().unwrap();
    assert!(!rej_rec.report.ok);
    assert!(
        rej_rec.hygiene.unhandled_rejections.is_empty(),
        "top-level rejected async promise must not be double-counted as unhandled: {:?}",
        rej_rec.hygiene.unhandled_rejections
    );

    // 4. Perturbation sweep catches `return new Date()` AND `throw new Error(String(Date.now()))`!
    let w_date = TestWorld::new(
        CodeSpec::module("export function f() { return new Date(); }", "date.ts", "f", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let p_date = run_perturbation_sweep(&w_date, &PerturbationConfig::default()).unwrap();
    assert!(
        p_date.findings.iter().any(|f| f.code == "HIDDEN_INPUT_DEPENDENCE"),
        "perturbation must catch `return new Date()`"
    );

    let w_throw_ts = TestWorld::new(
        CodeSpec::module(
            r#"export function f() { throw new Error("t=" + Date.now()); }"#,
            "ts_err.ts",
            "f",
            vec![],
        ),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let p_throw = run_perturbation_sweep(&w_throw_ts, &PerturbationConfig::default()).unwrap();
    assert!(
        p_throw.findings.iter().any(|f| f.code == "HIDDEN_INPUT_DEPENDENCE"),
        "perturbation must catch clock-dependent thrown error messages"
    );

    // 5. CrashRestartConfig::default() enforces state convergence!
    assert!(CrashRestartConfig::default().require_state_convergence);

    // 3. Temporal Protocol Predicates (EffectRule::Before, AtMost, Exactly, AbsentAfter)
    let proto_src = r#"
export function payWithoutAuth() {
  tools.kv_put({ key: "charge", value: 100 });
  tools.kv_get({ key: "auth" });
  tools.kv_put({ key: "charge", value: 200 });
}
"#;
    let w_proto = TestWorld::new(
        CodeSpec::module(proto_src, "pay.ts", "payWithoutAuth", vec![]),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    let rec = w_proto.run_trial().unwrap();
    let rules = vec![
        EffectRule::Before {
            first: "kv_get".into(),
            second: "kv_put".into(),
        },
        EffectRule::AtMost {
            tool: "kv_put".into(),
            max: 1,
        },
        EffectRule::Exactly {
            tool: "kv_get".into(),
            count: 2,
        },
        EffectRule::AbsentAfter {
            trigger_tool: "kv_get".into(),
            forbidden_tool: "kv_put".into(),
        },
    ];
    let p_fs = check_effect_rules(&rec, &rules);
    assert_eq!(p_fs.len(), 4, "expected all 4 rules to fire: {:?}", p_fs);
    assert!(p_fs.iter().all(|f| !f.stack.is_empty()));
}
