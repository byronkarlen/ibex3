//! Integration tests for `LLP 0018.004` (domain-faithful adversarial exploration + guest
//! runtime contracts + shrinking + boundary truth pass, hostless `ibex-seam` lifetime & slab
//! rehearsals, and end-to-end `ibex3-verify` CLI smoke tests).

use ibex_verify::verify_rt::{JsonValue, ReplayValue};
use ibex_seam::{
    ContractShape, ContractValue, DEFAULT_DECODE_BUDGET_BYTES, SlabFieldKind, StringOffsetMode,
    TypedSlabBuilder, TypedSlabSchema,
};
use ibex_verify::*;
use std::process::Command;

#[test]
fn explore_domain_catches_neg_zero_under_contract_shape_and_shrinks_json_schema() {
    // 1. ContractShape::Number includes -0.0; `ibex.requires` discards 0 while `1/x > 0` fails on -0!
    let neg_zero_src = r#"
export function reciprocalSign(x: number): number {
  ibex.requires(Number.isFinite(x) && x >= 0, "non-negative finite");
  const inv = 1 / x;
  // Bug: assumes x >= 0 implies 1 / x === +Infinity or > 0 (fails for -0.0 where 1 / -0 === -Infinity!)
  ibex.ensures(inv > 0, "reciprocal of non-negative must be positive");
  return inv;
}
"#;
    let w_nz = TestWorld::new(
        CodeSpec::module(neg_zero_src, "nz.ts", "reciprocalSign", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_nz = explore_domain(
        &w_nz,
        &ValueDomain::ContractShape(ContractShape::Number),
        &ExploreConfig::default(),
    )
    .unwrap();
    assert!(rep_nz.discarded_requires >= 1);
    assert!(
        rep_nz.findings.iter().any(|f| f.code == "CONTRACT_VIOLATION"),
        "expected CONTRACT_VIOLATION for -0.0: {:?}",
        rep_nz
    );
    assert_eq!(
        rep_nz.minimal_counterexample,
        Some(ReplayValue::NumberBits((-0.0f64).to_bits()))
    );

    // 2. JsonSchema object exploration shrinks a failing threshold counterexample cleanly!
    let json_src = r#"
export function discount(req: { price: number; code: string }): number {
  ibex.requires(req.price >= 0, "non-negative price");
  const out = req.code === "__proto__" ? -1 : req.price * 0.9;
  ibex.ensures(out >= 0, "discount cannot be negative");
  return out;
}
"#;
    let schema = JsonValue::object([
        ("type", JsonValue::String("object".into())),
        (
            "required",
            JsonValue::Array(vec![
                JsonValue::String("price".into()),
                JsonValue::String("code".into()),
            ]),
        ),
        (
            "properties",
            JsonValue::object([
                (
                    "price",
                    JsonValue::object([
                        ("type", JsonValue::String("number".into())),
                        ("minimum", JsonValue::Number(0.0)),
                    ]),
                ),
                (
                    "code",
                    JsonValue::object([("type", JsonValue::String("string".into()))]),
                ),
            ]),
        ),
    ]);
    let w_js = TestWorld::new(
        CodeSpec::module(json_src, "disc.ts", "discount", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_js = explore_domain(
        &w_js,
        &ValueDomain::JsonSchema(schema),
        &ExploreConfig::default(),
    )
    .unwrap();
    assert!(rep_js.findings.iter().any(|f| f.code == "CONTRACT_VIOLATION"));
    assert!(rep_js.minimal_counterexample.is_some());

    // 3. Separate --check-boundaries truth pass catches cast drift during exploration!
    let cast_src = r#"
interface Payload { id: number; }
export function parseId(raw: string): number {
  const p = JSON.parse('{"id":"not_a_number"}') as Payload;
  return raw.length + (typeof p.id === "number" ? p.id : 0);
}
"#;
    let w_cast = TestWorld::new(
        CodeSpec::module(cast_src, "cast.ts", "parseId", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_cast = explore_domain(
        &w_cast,
        &ValueDomain::JsonSchema(JsonValue::object([(
            "type",
            JsonValue::String("string".into()),
        )])),
        &ExploreConfig {
            max_trials: 8,
            run_boundary_truth_pass: true,
            ..ExploreConfig::default()
        },
    )
    .unwrap();
    assert!(
        rep_cast
            .findings
            .iter()
            .any(|f| f.code == "BOUNDARY_TRUTH_VIOLATION"),
        "expected BOUNDARY_TRUTH_VIOLATION: {:?}",
        rep_cast.findings
    );
}

#[test]
fn seam_rehearsals_catch_detached_retention_revoked_handles_and_validate_slabs() {
    // 1. DetachedBufferScope: guest stashing view FAILS; guest calling .slice() PASSES!
    let stash_src = r#"
let cached: Uint8Array | null = null;
export function ingest(buf: Uint8Array) {
  cached = buf;
}
export function readBack() {
  return cached;
}
"#;
    let w_stash = TestWorld::new(
        CodeSpec::module(stash_src, "stash.ts", "ingest", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_stash =
        rehearse_detached_buffer_retention(&w_stash, "ingest", "readBack", b"hello_seam").unwrap();
    assert!(!rep_stash.passed);
    assert!(
        rep_stash
            .findings
            .iter()
            .any(|f| f.code == "SEAM_DETACHED_RETENTION")
    );

    let copy_src = r#"
let cached: Uint8Array | null = null;
export function ingest(buf: Uint8Array) {
  cached = buf.slice();
}
export function readBack() {
  return cached;
}
"#;
    let w_copy = TestWorld::new(
        CodeSpec::module(copy_src, "copy.ts", "ingest", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_copy =
        rehearse_detached_buffer_retention(&w_copy, "ingest", "readBack", b"hello_seam").unwrap();
    assert!(rep_copy.passed, "expected clean copy pass: {:?}", rep_copy.findings);

    // 2. HandleTable revocation: crashing guest fails; defensive guest passes!
    let bad_handle_src = r#"
let h: any = null;
export function save(handle: any) {
  h = handle;
  return (globalThis as any).readNativeHandle(h);
}
export function useLater() {
  return (globalThis as any).readNativeHandle(h);
}
"#;
    let w_bh = TestWorld::new(
        CodeSpec::module(bad_handle_src, "bh.ts", "save", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_bh = rehearse_handle_revocation(&w_bh, "save", "useLater", false).unwrap();
    assert!(!rep_bh.passed);
    assert!(
        rep_bh
            .findings
            .iter()
            .any(|f| f.code == "SEAM_REVOKED_HANDLE_UNHANDLED")
    );

    let good_handle_src = r#"
let h: any = null;
export function save(handle: any) {
  h = handle;
  return (globalThis as any).readNativeHandle(h);
}
export function useLater() {
  try {
    return (globalThis as any).readNativeHandle(h);
  } catch (e: any) {
    return e && e.code === "CAP_DENIED" ? "revoked_ok" : "other";
  }
}
"#;
    let w_gh = TestWorld::new(
        CodeSpec::module(good_handle_src, "gh.ts", "save", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_gh = rehearse_handle_revocation(&w_gh, "save", "useLater", true).unwrap();
    assert!(rep_gh.passed, "expected graceful handle revocation pass: {:?}", rep_gh.findings);

    // 3. TypedSlab round-trip validation + advisory polymorphic shape check!
    let schema = TypedSlabSchema::new(
        1,
        vec![
            ("id".into(), SlabFieldKind::U32, false),
            ("name".into(), SlabFieldKind::Str, true),
        ],
    )
    .unwrap();
    let mut builder = TypedSlabBuilder::new(
        &schema,
        10,
        2,
        StringOffsetMode::Utf8Bytes,
        DEFAULT_DECODE_BUDGET_BYTES,
    );
    builder.begin_row(1, 1, 0).unwrap();
    builder.set_u32(0, 7).unwrap();
    builder.set_str(1, "café").unwrap();
    builder.finish_row().unwrap();
    builder.begin_row(2, 1, 0).unwrap();
    builder.set_u32(0, 9).unwrap();
    builder.set_null(1).unwrap();
    builder.finish_row().unwrap();
    let slab = builder.finish().unwrap();

    let slab_src = r#"
export function transform(rows: { id: number; name: string | null }[]) {
  return rows.map((r, idx) => idx === 0
    ? { id: r.id * 10, label: r.name ?? "none" }
    : { label: r.name ?? "none", id: r.id * 10 }
  );
}
"#;
    let w_slab = TestWorld::new(
        CodeSpec::module(slab_src, "slab.ts", "transform", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let out_shape = ContractShape::List(Box::new(ContractShape::Record(vec![
        ("id".into(), ContractShape::Number),
        ("label".into(), ContractShape::String),
    ])));
    let (rep_slab, val) =
        rehearse_typed_slab_roundtrip(&w_slab, "transform", &schema, &slab, &out_shape, true)
            .unwrap();
    assert!(rep_slab.passed, "polymorphic shape is advisory Warning only, not Error!");
    assert!(
        rep_slab
            .findings
            .iter()
            .any(|f| f.code == "SEAM_POLYMORPHIC_OUTPUT_SHAPE" && f.severity == Severity::Warning)
    );
    assert_eq!(
        val,
        Some(ContractValue::List(vec![
            ContractValue::Record(vec![
                ContractValue::Number(70.0),
                ContractValue::String("café".into()),
            ]),
            ContractValue::Record(vec![
                ContractValue::Number(90.0),
                ContractValue::String("none".into()),
            ]),
        ]))
    );

    // 4. Async handle revocation microtask rejection is caught (not silently dropped)!
    let async_revoke_src = r#"
let saved: any = null;
export function ingest(h: any) { saved = h; }
export async function afterRevoke() {
  return readNativeHandle(saved);
}
"#;
    let w_async_rev = TestWorld::new(
        CodeSpec::module(async_revoke_src, "async_rev.ts", "ingest", vec![]),
        Box::new(StatelessHostModel),
        HostConfig::default(),
    )
    .unwrap();
    let rep_async_rev =
        rehearse_handle_revocation(&w_async_rev, "ingest", "afterRevoke", false).unwrap();
    assert!(
        !rep_async_rev.passed,
        "async export crashing on revoked handle must fail seam rehearsal"
    );

    // 5. explore_domain preserves HostModel in --check-boundaries truth pass & rejects OutOfFuel even under allow_throws=true!
    let tool_cast_src = r#"
export function run(x: number): number {
  const got = tools.kv_get({ key: "k" }) as string;
  return got.length + x;
}
"#;
    let kv = KvHostModel::new();
    let w_tool_cast = TestWorld::new(
        CodeSpec::module(tool_cast_src, "tool_cast.ts", "run", vec![]),
        Box::new(kv),
        HostConfig::default(),
    )
    .unwrap();
    let exp_cfg = ExploreConfig {
        max_trials: 4,
        allow_throws: true,
        run_boundary_truth_pass: true,
        boundary_cast_scope: ibex_compile::BoundaryCastScope::TrustBoundaries,
        ..ExploreConfig::default()
    };
    let exp_rep = explore_domain(
        &w_tool_cast,
        &ValueDomain::JsonSchema(JsonValue::object([("type", JsonValue::String("number".into()))])),
        &exp_cfg,
    )
    .unwrap();
    assert!(
        exp_rep
            .findings
            .iter()
            .any(|f| f.code == "BOUNDARY_TRUTH_VIOLATION"),
        "boundary truth pass must preserve world.host_model() and catch `tools.kv_get() as string` on null: {:?}",
        exp_rep.findings
    );

    let oof_src = "export function spin(x: number) { while (true) {} }";
    let small_cfg = HostConfig {
        fuel_budget: 2_000,
        ..HostConfig::default()
    };
    let w_oof = TestWorld::new(
        CodeSpec::module(oof_src, "oof.ts", "spin", vec![]),
        Box::new(StatelessHostModel),
        small_cfg,
    )
    .unwrap();
    let exp_oof = explore_domain(
        &w_oof,
        &ValueDomain::JsonSchema(JsonValue::object([("type", JsonValue::String("number".into()))])),
        &ExploreConfig {
            max_trials: 2,
            allow_throws: true,
            ..ExploreConfig::default()
        },
    )
    .unwrap();
    assert!(
        exp_oof
            .findings
            .iter()
            .any(|f| f.code == "EXPLORE_RUNTIME_STOP"),
        "allow_throws=true must NEVER swallow OutOfFuel stops: {:?}",
        exp_oof.findings
    );
}

#[test]
fn cli_ibex3_verify_audit_and_diff_json_smoke() {
    let bin = env!("CARGO_BIN_EXE_ibex3-verify");
    let tmp = std::env::temp_dir().join("ibex3_verify_cli_smoke");
    let _ = std::fs::create_dir_all(&tmp);
    let f1 = tmp.join("a.ts");
    let f2 = tmp.join("b.ts");
    std::fs::write(&f1, "export function add(n: number) { let s = 0; for (let i = 0; i < n; i++) s += i; return s; }").unwrap();
    std::fs::write(&f2, "export function add(n: number) { return (n * (n - 1)) / 2; }").unwrap();

    let out = Command::new(bin)
        .args([
            "audit",
            f1.to_str().unwrap(),
            "--entry",
            "add",
            "--args-json",
            "[10]",
            "--expect-complexity",
            "ON",
            "--json",
        ])
        .output()
        .expect("run ibex3-verify audit");
    assert!(out.status.success(), "stderr={}", String::from_utf8_lossy(&out.stderr));
    let json = JsonValue::parse(&String::from_utf8_lossy(&out.stdout)).expect("valid JSON");
    assert_eq!(json.get("passed").and_then(JsonValue::as_bool), Some(true));

    let out_diff = Command::new(bin)
        .args([
            "diff",
            f1.to_str().unwrap(),
            f2.to_str().unwrap(),
            "--entry",
            "add",
            "--args-json",
            "[25]",
            "--json",
        ])
        .output()
        .expect("run ibex3-verify diff");
    assert!(
        out_diff.status.success(),
        "stderr={}",
        String::from_utf8_lossy(&out_diff.stderr)
    );
    let djson = JsonValue::parse(&String::from_utf8_lossy(&out_diff.stdout)).expect("valid JSON");
    assert_eq!(djson.get("passed").and_then(JsonValue::as_bool), Some(true));

    // Verify `audit` fails on throwing export (`AUDIT_TURN_FAILED`)!
    let f_throw = tmp.join("throw.ts");
    std::fs::write(&f_throw, r#"export function f() { throw new Error("broken"); }"#).unwrap();
    let out_throw = Command::new(bin)
        .args(["audit", f_throw.to_str().unwrap(), "--entry", "f", "--json"])
        .output()
        .expect("run ibex3-verify audit throwing");
    assert!(!out_throw.status.success());
    let tjson = JsonValue::parse(&String::from_utf8_lossy(&out_throw.stdout)).expect("valid JSON");
    assert_eq!(tjson.get("passed").and_then(JsonValue::as_bool), Some(false));

    // Verify `explore` respects `minLength: 1` (never generates empty string `""`)!
    let f_minlen = tmp.join("minlen.ts");
    let f_schema = tmp.join("minlen.schema.json");
    std::fs::write(
        &f_minlen,
        r#"export function f(s: string) { if (s.length < 1) throw new Error("empty"); return s.length; }"#,
    )
    .unwrap();
    std::fs::write(&f_schema, r#"{"type":"string","minLength":1}"#).unwrap();
    let out_exp = Command::new(bin)
        .args([
            "explore",
            f_minlen.to_str().unwrap(),
            "--entry",
            "f",
            "--schema",
            f_schema.to_str().unwrap(),
            "--trials",
            "16",
            "--json",
        ])
        .output()
        .expect("run ibex3-verify explore minLength");
    assert!(
        out_exp.status.success(),
        "explore with minLength:1 must never generate empty string; stdout={}",
        String::from_utf8_lossy(&out_exp.stdout)
    );

    let _ = std::fs::remove_dir_all(&tmp);
}
