//! Integration tests for `LLP 0018.001` (quiescence hygiene, persistent-realm GC retention,
//! deterministic cost envelopes, N+1 detection, dict-shape warnings & geometric scaling).

use ibex_verify::verify_rt::ReplayValue;
use ibex_compile::BoundaryCastScope;
use ibex_verify::*;
use std::collections::BTreeMap;

#[test]
fn quiescence_catches_hung_promise_timer_unhandled_rejection_handle_and_globals() {
    // 1. Hung top-level async function promise -> HYGIENE_HUNG_PROMISE naming user async function!
    let hung_src = r#"
export async function stalledWorkflow() {
  await new Promise(() => {});
  return 1;
}
"#;
    let w_hung = TestWorld::new(
        CodeSpec::module(hung_src, "hung.ts", "stalledWorkflow", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rec_hung = w_hung.run_trial().unwrap();
    let fs_hung = check_quiescence(&rec_hung, &HygieneConfig::default());
    let hung_f = fs_hung
        .iter()
        .find(|f| f.code == "HYGIENE_HUNG_PROMISE")
        .expect("expected HYGIENE_HUNG_PROMISE");
    assert!(
        hung_f.stack.iter().any(|fr| fr.fn_name == "stalledWorkflow")
            || hung_f.message.contains("stalledWorkflow"),
        "expected unwrapped user async function name in {:?}",
        hung_f
    );

    // 2. Leaked setInterval -> HYGIENE_LEAKED_TIMER (sync export returns immediately while timer stays live!)
    let timer_src = r#"
export function startLeak() {
  setInterval(() => {}, 1000);
  return "started";
}
"#;
    let hc = HostConfig {
        max_virtual_advance_ms: 5_000,
        ..HostConfig::default()
    };
    let w_timer = TestWorld::new(
        CodeSpec::module(timer_src, "timer.ts", "startLeak", vec![]),
        Box::new(StatelessHostModel),
        hc,
    )
    .unwrap();
    let rec_timer = w_timer.run_trial().unwrap();
    let fs_timer = check_quiescence(&rec_timer, &HygieneConfig::default());
    assert!(
        fs_timer.iter().any(|f| f.code == "HYGIENE_LEAKED_TIMER"),
        "expected HYGIENE_LEAKED_TIMER in {:?}",
        fs_timer
    );

    // 3. Unhandled Promise rejection -> HYGIENE_UNHANDLED_REJECTION
    let rej_src = r#"
export function fireAndForget() {
  Promise.reject(new Error("boom_unhandled"));
  return 1;
}
"#;
    let w_rej = TestWorld::new(
        CodeSpec::module(rej_src, "rej.ts", "fireAndForget", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rec_rej = w_rej.run_trial().unwrap();
    let fs_rej = check_quiescence(&rec_rej, &HygieneConfig::default());
    assert!(
        fs_rej.iter().any(|f| f.code == "HYGIENE_UNHANDLED_REJECTION"),
        "expected HYGIENE_UNHANDLED_REJECTION in {:?}",
        fs_rej
    );

    // 4. Global pollution + leaked HandleTable delta
    let poll_src = r#"
export function pollute() {
  (globalThis as any).strayGlobal = 123;
  return 1;
}
"#;
    let w_poll = TestWorld::new(
        CodeSpec::module(poll_src, "poll.ts", "pollute", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rec_poll = w_poll.run_trial().unwrap();
    let fs_poll = check_quiescence_with_handles(&rec_poll, &HygieneConfig::default(), 2);
    assert!(fs_poll.iter().any(|f| f.code == "HYGIENE_GLOBAL_POLLUTION"));
    assert!(fs_poll.iter().any(|f| f.code == "HYGIENE_LEAKED_HANDLE"));

    // 5. Clean async turn -> 0 findings!
    let clean_src = r#"
export async function cleanTurn(): Promise<number> {
  const x = await Promise.resolve(21);
  return x * 2;
}
"#;
    let w_clean = TestWorld::new(
        CodeSpec::module(clean_src, "clean.ts", "cleanTurn", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rec_clean = w_clean.run_trial().unwrap();
    assert!(rec_clean.report.ok);
    let fs_clean = check_quiescence(&rec_clean, &HygieneConfig::default());
    assert!(fs_clean.is_empty(), "expected 0 findings, got {:?}", fs_clean);
}

#[test]
fn retention_passes_bounded_cache_and_catches_unbounded_leak_with_gc_invariant_path() {
    let cfg = RetentionConfig {
        warmup_turns: 4,
        interval_turns: 16,
        max_growth_bytes: 0,
        top_paths: 5,
    };

    // 1. Bounded cache (max size 8) fills during warmup + interval 1 -> 0 growth in interval 2!
    let bounded_src = r#"
const cache: { id: number; payload: string }[] = [];
export function handleTurn(i: number): number {
  cache.push({ id: i, payload: "payload_" + i });
  if (cache.length > 8) {
    cache.shift();
  }
  return cache.length;
}
"#;
    let w_ok = TestWorld::new(
        CodeSpec::module(bounded_src, "bounded.ts", "handleTurn", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_ok = check_retention_with_args(&w_ok, &cfg, |i| {
        vec![ReplayValue::NumberBits((i as f64).to_bits())]
    })
    .unwrap();
    assert_eq!(rep_ok.user_growth_2, 0, "bounded cache should not grow in interval 2: {:?}", rep_ok);
    assert!(
        !rep_ok.findings.iter().any(|f| f.code == "RETENTION_LEAK"),
        "unexpected RETENTION_LEAK: {:?}",
        rep_ok.findings
    );

    // 2. Unbounded global cache leaks every turn -> RETENTION_LEAK naming Globals.leakedCache!
    let leaky_src = r#"
(globalThis as any).leakedCache = [];
export function handleTurn(i: number): number {
  (globalThis as any).leakedCache.push({ id: i, data: "item_payload_" + i + "_extra_bytes" });
  return (globalThis as any).leakedCache.length;
}
"#;
    let w_leak = TestWorld::new(
        CodeSpec::module(leaky_src, "leaky.ts", "handleTurn", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_leak = check_retention_with_args(&w_leak, &cfg, |i| {
        vec![ReplayValue::NumberBits((i as f64).to_bits())]
    })
    .unwrap();
    assert!(rep_leak.user_growth_2 > 0);
    assert!(
        rep_leak.findings.iter().any(|f| f.code == "RETENTION_LEAK"),
        "expected RETENTION_LEAK"
    );
    assert!(
        rep_leak
            .growing_retainers
            .iter()
            .any(|r| r.path.contains("Globals.leakedCache")),
        "expected Globals.leakedCache in {:?}",
        rep_leak.growing_retainers
    );
}

#[test]
fn cost_envelopes_scaling_n_plus_one_dict_shape_and_instrumented_refusal() {
    // 1. Linear JS loop passes O(N)
    let linear_src = r#"
export function linearSum(n: number): number {
  let acc = 0;
  for (let i = 0; i < n; i++) {
    acc += i;
  }
  return acc;
}
"#;
    let w_lin = TestWorld::new(
        CodeSpec::module(linear_src, "lin.ts", "linearSum", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_lin = check_scaling(
        &w_lin,
        &ScalingConfig {
            sizes: vec![16, 32, 64, 128, 256],
            expected_fuel: ComplexityClass::ON,
            expected_cap_calls: None,
        },
    )
    .unwrap();
    assert!(
        rep_lin.findings.is_empty(),
        "linear loop failed O(N): exp={:.2} {:?}",
        rep_lin.fuel_exponent,
        rep_lin.findings
    );

    // 2. Quadratic JS loop fails O(N log N) and attributes exact function name via Profiler .folded!
    let quad_src = r#"
function slowQuadraticPairs(n: number): number {
  let acc = 0;
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      acc += (i ^ j);
    }
  }
  return acc;
}
export function run(n: number): number {
  return slowQuadraticPairs(n);
}
"#;
    let w_quad = TestWorld::new(
        CodeSpec::module(quad_src, "quad.ts", "run", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_quad = check_scaling(
        &w_quad,
        &ScalingConfig {
            sizes: vec![16, 32, 64, 128],
            expected_fuel: ComplexityClass::ONLogN,
            expected_cap_calls: None,
        },
    )
    .unwrap();
    assert!(
        rep_quad
            .findings
            .iter()
            .any(|f| f.code == "COST_SCALING_EXCEEDED"),
        "expected COST_SCALING_EXCEEDED (exp={:.2})",
        rep_quad.fuel_exponent
    );
    let hotspot = rep_quad.attributed_hotspot.as_deref().unwrap_or("");
    assert!(
        hotspot.contains("slowQuadraticPairs"),
        "expected Profiler .folded attribution to name slowQuadraticPairs, got: {hotspot:?}"
    );

    // 3. N+1 tool calls fail max_cap_calls, and dynamic delete emits advisory Warning COST_SHAPE_DICT_DECAY!
    let n1_src = r#"
export function fetchAll(): number {
  const bag: Record<string, number> = { a: 1, b: 2, c: 3 };
  delete bag.b;
  for (let i = 0; i < 6; i++) {
    tools.kv_get({ key: "k" + i });
  }
  return 6;
}
"#;
    let w_n1 = TestWorld::new(
        CodeSpec::module(n1_src, "n1.ts", "fetchAll", vec![]),
        Box::new(KvHostModel::new()),
        HostConfig::default(),
    )
    .unwrap();
    let rec_n1 = w_n1.run_trial().unwrap();
    let mut caps = BTreeMap::new();
    caps.insert("kv_get".into(), 2);
    let fs_n1 = check_cost_envelope(
        &w_n1,
        &rec_n1,
        &CostEnvelopeConfig {
            max_cap_calls: caps,
            warn_on_dict_shape_decay: true,
            ..CostEnvelopeConfig::default()
        },
    )
    .unwrap();
    assert!(fs_n1.iter().any(|f| f.code == "COST_CAP_CALLS_EXCEEDED" && f.severity == Severity::Error));
    assert!(fs_n1.iter().any(|f| f.code == "COST_SHAPE_DICT_DECAY" && f.severity == Severity::Warning));

    // 4. Cost envelope MUST refuse boundary-instrumented TestWorld!
    let w_checked = TestWorld::new_checked(
        CodeSpec::module(linear_src, "lin.ts", "linearSum", vec![ReplayValue::NumberBits(10.0f64.to_bits())]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
        BoundaryCastScope::TrustBoundaries,
    )
    .unwrap();
    let rec_checked = w_checked.run_trial().unwrap();
    let err = check_cost_envelope(&w_checked, &rec_checked, &CostEnvelopeConfig::default()).unwrap_err();
    assert!(err.contains("COST_INSTRUMENTED_BUILD_REFUSED"), "got: {err}");
}
