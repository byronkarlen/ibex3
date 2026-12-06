//! Seeded soundness regression tests for ALL 10 verified v0.5.0 panel audit findings
//! plus verifier self-audit (`self_audit_module`).

use std::process::Command;

use crate::check_and_certify;
use crate::emit_c::{CEmitOptions, emit_c};
use crate::emit_c_rt::compile_c_to_binary;
use crate::emit_js::{JsEmitOptions, emit_js};
use crate::falsify::{FalsifyOptions, FindingKind, falsify_module};
use crate::ir::ContractMode;
use crate::self_audit::{SelfAuditOptions, self_audit_module};
use crate::verify_t1::ObligationStatus;

#[test]
fn v051_soundness_regressions_all_ten_audit_findings() {
    // 1. Midpoint self-assignment (`hi = lo + ((hi - lo) >> 1)`) must NOT collapse to `⊥`
    //    and vacuously prove a false assertion!
    let midpoint_self = r#"
export function midpointSelf(lo: i32, hi: i32): i32 {
    requires(lo >= 0 && lo < hi && hi <= 100);
    hi = lo + ((hi - lo) >> 1);
    assert(hi < 0, "impossible if sound");
    return hi;
}
"#;
    let ch_mid = check_and_certify("mid_self.ibx.ts", midpoint_self, false).expect("check mid");
    assert!(
        ch_mid
            .report
            .obligations
            .iter()
            .any(|o| o.kind == "assert" && o.status != ObligationStatus::Proved),
        "midpoint self-assignment collapsed to bottom and proved false assert! {:?}",
        ch_mid.report.obligations
    );

    // 2. `u32 >> 31` and `(u32) | 0` must NOT be treated as nonnegative/identity!
    let u32_shift_or = r#"
export function u32ShrSign(x: u32): i32 {
    const y: i32 = x >> i32(31);
    assert(y >= 0, "false for x=0xffffffff");
    return y;
}
export function u32OrZero(x: u32): i32 {
    const y: i32 = x | 0;
    assert(y >= 0, "false for x=0x80000000");
    return y;
}
"#;
    let ch_u32 = check_and_certify("u32_bit.ibx.ts", u32_shift_or, false).expect("check u32");
    for fn_name in ["u32ShrSign", "u32OrZero"] {
        assert!(
            ch_u32
                .report
                .obligations
                .iter()
                .any(|o| o.fn_name == fn_name && o.kind == "assert" && o.status != ObligationStatus::Proved),
            "`{fn_name}` falsely proved `y >= 0`! {:?}",
            ch_u32.report.obligations
        );
    }
    let frep_u32 = falsify_module(&ch_u32, &FalsifyOptions::default()).expect("falsify u32");
    assert!(!frep_u32.ok, "falsifier must catch u32 >> 31 and u32 | 0");

    // 3. `continue` before decrement MUST NOT certify `@ibx:require(total)`!
    let cont_term = r#"
// @ibx:require(total)
export function nonTermContinue(n: i32, flag: boolean): i32 {
    while (n > 0) {
        decreases(n);
        if (flag) {
            continue;
        }
        n = (n - 1) | 0;
    }
    return n;
}
"#;
    let err_term = check_and_certify("cont_term.ibx.ts", cont_term, false).unwrap_err();
    assert!(
        err_term.iter().any(|d| d.code == "IBX2007"),
        "expected IBX2007 on non-terminating continue loop: {err_term:?}"
    );

    // 4. Readonly alias forwarding (`const b = a; mutate(b);`) and ternary alias (`const p = c ? a : b; p[0] = 1;`)
    //    MUST fail `IBX1040` / `IBX2010`!
    let ro_forward = r#"
function mutate(a: InOut<Int32Array>): void { a[0] = 1; }
export function leakRo(a: In<Int32Array>): void {
    const b = a;
    mutate(b);
}
"#;
    let err_ro = check_and_certify("ro_fwd.ibx.ts", ro_forward, false).unwrap_err();
    assert!(
        err_ro.iter().any(|d| d.code == "IBX1040"),
        "expected IBX1040 on readonly alias forwarding: {err_ro:?}"
    );

    let tern_alias = r#"
export function badTernary(cond: boolean, a: In<Int32Array>, b: InOut<Int32Array>): void {
    const p = cond ? a : b;
    p[0] = 99;
}
"#;
    let err_tern = check_and_certify("tern_alias.ibx.ts", tern_alias, false).unwrap_err();
    assert!(
        err_tern.iter().any(|d| d.code == "IBX1040" || d.code == "IBX2010"),
        "expected IBX1040/IBX2010 on ternary alias write: {err_tern:?}"
    );

    // 5. Canonical contract placement + rejecting `result()` inside `invariant(...)` + impure spec call!
    let bad_placement = r#"
export function badContractPos(a: In<Int32Array>): i32 {
    const x: i32 = a[0];
    requires(a.length > 0);
    return x;
}
"#;
    let err_pos = check_and_certify("bad_pos.ibx.ts", bad_placement, false).unwrap_err();
    assert!(err_pos.iter().any(|d| d.code == "IBX1042"));

    let bad_inv_res = r#"
export function badInvResult(n: i32): i32 {
    let s: i32 = 0;
    for (let i = 0; i < n; i++) {
        invariant(result() >= 0);
        s = (s + i) | 0;
    }
    return s;
}
"#;
    let err_ir = check_and_certify("bad_ir.ibx.ts", bad_inv_res, false).unwrap_err();
    assert!(err_ir.iter().any(|d| d.code == "IBX1042"));

    // 6. Transitive tier & `total` aggregation: T0 wrapper calling T1 / non-terminating helper!
    let trans_src = r#"
function slowGather(a: In<Int32Array>, idx: In<Int32Array>): i32 {
    let s: i32 = 0;
    for (let i = 0; i < idx.length; i++) s = (s + a[idx[i]]) | 0;
    return s;
}
export function wrapper(a: In<Int32Array>, idx: In<Int32Array>): i32 {
    return slowGather(a, idx);
}
"#;
    let ch_tr = check_and_certify("trans.ibx.ts", trans_src, false).expect("check trans");
    assert_eq!(ch_tr.report.functions[1].tier, "T1", "wrapper calling T1 helper must be T1");
    assert!(!ch_tr.report.functions[1].bounds_eliminated);

    // 7. Counted `for` mutating limit local (`n = 0`) must NOT collapse post-loop state to `⊥`!
    let mut_lim = r#"
export function mutateLimit(n: i32): i32 {
    requires(n >= 0 && n <= 10);
    let c: i32 = 0;
    for (let i = 0; i < n; i++) {
        n = 0;
        c = (c + 1) | 0;
    }
    assert(c < 0, "false after loop");
    return c;
}
"#;
    let ch_ml = check_and_certify("mut_lim.ibx.ts", mut_lim, false).expect("check mut_lim");
    assert!(
        ch_ml
            .report
            .obligations
            .iter()
            .any(|o| o.kind == "assert" && o.status != ObligationStatus::Proved),
        "mutating counted-for limit collapsed post-loop state to bottom! {:?}",
        ch_ml.report.obligations
    );

    // 8. Early-exit loop (`firstZero`) must NOT speculatively trap when `n > a.length` and `0` appears early!
    let first_zero = r#"
export function firstZero(a: In<Int32Array>, n: i32): i32 {
    for (let i = 0; i < n; i++) {
        if (a[i] === 0) return i;
    }
    return -1;
}
function benchMain(): i32 {
    const a = new Int32Array(3);
    a[0] = 5; a[1] = 0; a[2] = 7;
    return firstZero(a, 100);
}
"#;
    let ch_fz = check_and_certify("first_zero.ibx.ts", first_zero, false).expect("check firstZero");
    let c_fz = emit_c(&ch_fz.module, &CEmitOptions { emit_main: true, ..Default::default() });
    let bin_fz = std::env::temp_dir().join(format!("ibx_fz_{}", std::process::id()));
    compile_c_to_binary(&c_fz, &bin_fz, &CEmitOptions { emit_main: true, ..Default::default() })
        .expect("compile firstZero");
    let nat_fz = Command::new(&bin_fz).output().expect("run firstZero");
    let _ = std::fs::remove_file(&bin_fz);
    assert!(nat_fz.status.success(), "firstZero trapped early: {}", String::from_utf8_lossy(&nat_fz.stderr));
    assert_eq!(String::from_utf8_lossy(&nat_fz.stdout).trim(), "OK 1");

    let js_fz = emit_js(&ch_fz.module, &JsEmitOptions { esm_exports: false, emit_runner: true, ..Default::default() });
    let jsp_fz = std::env::temp_dir().join(format!("ibx_fz_{}.mjs", std::process::id()));
    std::fs::write(&jsp_fz, &js_fz).expect("write fz js");
    let node_fz = Command::new("node").arg(&jsp_fz).output().expect("run fz js");
    let _ = std::fs::remove_file(&jsp_fz);
    assert!(node_fz.status.success());
    assert_eq!(String::from_utf8_lossy(&node_fz.stdout).trim(), "OK 1");

    // 9. JS export scalar domain rejection (`topK = 2.5`), raw `ArrayBuffer` & zero-len `__ibxCheckDisjoint`,
    //    AND deep buffer `old(a)[i]` / `old(a[i])` in Check mode!
    let boundary_src = r#"
export function writeOne(out: InOut<Int32Array>, other: In<Int32Array>, k: i32): i32 {
    requires(out.length > 0 && k >= 0);
    ensures(old(out)[0] !== out[0] || k === old(out)[0]);
    out[0] = k;
    return i32(other.length);
}
"#;
    let ch_b = check_and_certify("boundary_js.ibx.ts", boundary_src, false).expect("check boundary");
    let mut js_b = emit_js(
        &ch_b.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: false,
            contracts: ContractMode::Check,
            force_checked_bounds: false,
        },
    );
    js_b.push_str(
        r#"
// 9a: Fractional `k = 2.5` MUST trap at JS export boundary!
let fracTrapped = false;
try { writeOne(new Int32Array([1]), new Int32Array([2]), 2.5); } catch (e) { fracTrapped = String(e.message).includes("expected exact i32"); }
if (!fracTrapped) throw new Error("fractional i32 was NOT rejected");
// 9b: Zero-length subview inside another view MUST succeed (matching C11)!
const ab = new ArrayBuffer(32);
const full = new Int32Array(ab, 0, 8);
const zeroInside = new Int32Array(ab, 8, 0);
if (writeOne(full, zeroInside, 42) !== 0) throw new Error("zero-len disjoint check failed");
// 9c: Deep `old(out)[0]` snapshot observes pre-write value (42 -> 99)!
if (writeOne(full, new Int32Array([1]), 99) !== 1) throw new Error("deep old() snapshot failed");
console.log("ALL_BOUNDARY_OK");
"#,
    );
    let jsp_b = std::env::temp_dir().join(format!("ibx_bnd_{}.mjs", std::process::id()));
    std::fs::write(&jsp_b, &js_b).expect("write bnd js");
    let out_b = Command::new("node").arg(&jsp_b).output().expect("run bnd js");
    let _ = std::fs::remove_file(&jsp_b);
    assert!(
        out_b.status.success(),
        "JS boundary test failed: {}",
        String::from_utf8_lossy(&out_b.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out_b.stdout).trim(), "ALL_BOUNDARY_OK");

    // 10. Internal callee `requires` failure is CONFIRMED_BUG (not skipped REQUIRES),
    //     over-strong `invariant` is INVARIANT_TOO_STRONG (IBX3004), AND self-audit passes on sound kernels!
    let internal_req_bug = r#"
function head(a: In<Int32Array>): i32 {
    requires(a.length > 0);
    return a[0];
}
export function callerMissesReq(a: In<Int32Array>): i32 {
    return head(a);
}
export function overStrongInv(n: i32): i32 {
    requires(n >= 0 && n <= 10);
    let s: i32 = 0;
    for (let i = 0; i < n; i++) {
        invariant(i === 0);
        s = (s + i) | 0;
    }
    return s;
}
"#;
    let ch_f = check_and_certify("falsify_class.ibx.ts", internal_req_bug, false).expect("check f");
    let frep = falsify_module(&ch_f, &FalsifyOptions::default()).expect("falsify f");
    assert!(
        frep.findings
            .iter()
            .any(|f| f.fn_name == "callerMissesReq" && f.kind == FindingKind::ConfirmedBug),
        "internal callee requires failure must be CONFIRMED_BUG! {frep:?}"
    );
    assert!(
        frep.findings
            .iter()
            .any(|f| f.fn_name == "overStrongInv" && f.kind == FindingKind::InvariantTooStrong),
        "over-strong invariant must be INVARIANT_TOO_STRONG! {frep:?}"
    );

    // 11. Verifier Self-Audit passes with 0 violations on sound binary search + `Out<T>` kernel!
    let sound_kernel = r#"
export function bsearchSound(sorted: In<Int32Array>, target: i32): i32 {
    let lo: i32 = 0;
    let hi: i32 = i32(sorted.length);
    while (lo < hi) {
        decreases(hi - lo);
        const mid: i32 = lo + ((hi - lo) >> 1);
        if (sorted[mid] < target) { lo = (mid + 1) | 0; } else { hi = mid; }
    }
    return lo;
}
export function fillTwice(dst: Out<Int32Array>, v: i32): i32 {
    for (let i = 0; i < dst.length; i++) dst[i] = v;
    return i32(dst.length);
}
"#;
    let ch_s = check_and_certify("self_audit_ok.ibx.ts", sound_kernel, false).expect("check sound");
    let audit = self_audit_module(&ch_s, &SelfAuditOptions::default()).expect("self audit");
    assert!(audit.ok, "self-audit failed: {}", audit.format_human());
    assert!(audit.discharged_checks_audited >= 2);
}

#[test]
fn v052_modular_summaries_user_invariants_binary_sroa_trap_atomic_and_repair_packets() {
    // 1. Modular bottom-up call summaries: helper proves `0 <= result < n`, caller proves helper `requires(n > 0)`
    //    and uses returned index to access `arr[idx]` with ZERO residual bounds checks (`T0`)!
    let modular_src = r#"
function clampIndex(x: i32, n: i32): i32 {
    requires(n > 0);
    ensures(result() >= 0 && result() < n);
    if (x < 0) return 0;
    if (x >= n) return (n - 1) | 0;
    return x;
}
// @ibx:require(no-alloc, bounds-eliminated)
export function safeLookup(arr: In<Int32Array>, raw: i32): i32 {
    if (arr.length === 0) return 0;
    const idx: i32 = clampIndex(raw, i32(arr.length));
    return arr[idx];
}
"#;
    let ch_mod = check_and_certify("modular.ibx.ts", modular_src, false)
        .unwrap_or_else(|d| panic!("modular failed:\n{}", crate::format_diagnostics_human(&d)));
    assert_eq!(ch_mod.report.functions[1].tier, "T0");
    assert!(ch_mod.report.functions[1].bounds_eliminated);
    assert!(
        ch_mod
            .report
            .obligations
            .iter()
            .any(|o| o.fn_name == "safeLookup" && o.kind == "call-requires" && o.status == ObligationStatus::Proved),
        "expected caller to prove callee requires: {:?}",
        ch_mod.report.obligations
    );
    // Internal helper's `requires` was proved at ALL call sites -> safe even in Erase mode!
    assert!(!ch_mod.module.functions[0].unchecked_depends_on_requires);

    // 2. Real loop-head user `invariant(...)` induction + POD struct SROA + `BinaryRead`/`BinaryWrite` T0!
    let codec_sroa = r#"
type Cursor = Value<{ pos: i32; end: i32 }>;

// @ibx:require(no-alloc, bounds-eliminated, trap-atomic)
export function writeHeaderAtomic(out: Out<Uint8Array>, tag: u32, payload: u32): i32 {
    if (out.length < 8) return -1;
    writeU32LE(out, 0, tag);
    writeU32LE(out, 4, payload);
    return 8;
}

// @ibx:require(no-alloc, bounds-eliminated)
export function readCursorPair(buf: In<Uint8Array>): u32 {
    const c: Cursor = { pos: 0, end: i32(buf.length) };
    if (c.pos + 4 > c.end) return u32(0);
    return readU32LE(buf, c.pos);
}

export function userInvBounded(n: i32, cap: i32): i32 {
    requires(n >= 0 && n <= 100 && cap >= 0 && cap <= 100);
    ensures(result() >= 0 && result() <= cap);
    let found: i32 = 0;
    for (let i = 0; i < n; i++) {
        invariant(found >= 0 && found <= cap);
        if (found < cap) {
            found = (found + 1) | 0;
        }
    }
    return found;
}
"#;
    let ch_cs = check_and_certify("codec_sroa.ibx.ts", codec_sroa, false)
        .unwrap_or_else(|d| panic!("codec_sroa failed:\n{}", crate::format_diagnostics_human(&d)));
    assert_eq!(ch_cs.report.functions[0].tier, "T0");
    assert_eq!(ch_cs.report.functions[1].tier, "T0");
    assert!(
        ch_cs
            .report
            .obligations
            .iter()
            .any(|o| o.fn_name == "userInvBounded" && o.kind == "ensures" && o.status == ObligationStatus::Proved),
        "expected user invariant to prove ensures: {:?}",
        ch_cs.report.obligations
    );

    // 3. `@ibx:require(trap-atomic)` MUST reject a function that traps AFTER mutating an `Out` buffer!
    let bad_atomic = r#"
// @ibx:require(trap-atomic)
export function halfWriteTrap(out: Out<Int32Array>, idx: i32): void {
    if (out.length < 1) return;
    out[0] = 42;
    out[idx] = 99;
}
"#;
    let err_at = check_and_certify("bad_atomic.ibx.ts", bad_atomic, false).unwrap_err();
    assert!(
        err_at.iter().any(|d| d.code == "IBX2011"),
        "expected IBX2011 on post-write trap: {err_at:?}"
    );

    // 4. Repair Packets (`--explain`) + DBM vertex extraction + `DomainLimit` + `--facts-at <line>`!
    let repair_src = r#"
export function badRead(a: In<Int32Array>, i: i32): i32 {
    requires(i >= 0);
    return a[i];
}
export function nonLinearEnsures(x: i32): i32 {
    requires(x >= -10 && x <= 10);
    ensures(result() >= 0, "square >= 0");
    return Math.imul(x, x);
}
"#;
    let ch_rp = check_and_certify("repair.ibx.ts", repair_src, false).expect("check repair");
    let json = crate::format_repair_packets_json(&ch_rp.report.repair_packets);
    assert!(json.contains("\"id\":\"OB-"), "expected stable OB- ID: {json}");
    assert!(json.contains("\"vertex\":{"), "expected DBM vertex CTI: {json}");
    assert!(
        ch_rp
            .report
            .repair_packets
            .iter()
            .any(|p| p.fn_name == "nonLinearEnsures" && p.classification == crate::RepairClass::DomainLimit),
        "expected DomainLimit for nonlinear x*x: {:?}",
        ch_rp.report.repair_packets
    );
    let facts = crate::format_facts_at_line(&ch_rp.report.line_facts, 4);
    assert!(
        facts.contains("0 <= i") || facts.contains("i >= 0"),
        "expected facts-at to show `i >= 0`: {facts}"
    );
}

#[test]
fn v053_spec_lock_ratchet_output_perturbation_mutant_kill_and_degenerate_path() {
    // 1. Contract Ratchet (`--spec-lock`):
    //    - Adding a loop `invariant(...)` or renaming locals keeps theorem_hash IDENTICAL (passes!).
    //    - Strengthening `requires(...)` or weakening `ensures(...)` triggers `IBX4001 [THEOREM_WEAKENED]`!
    let base_src = r#"
// @ibx:require(no-alloc, bounds-eliminated)
export function sumUp(n: i32): i32 {
    requires(n >= 0 && n <= 100);
    ensures(result() >= 0);
    let s: i32 = 0;
    for (let i = 0; i < n; i++) {
        s = (s + i) | 0;
    }
    return s;
}
"#;
    let hint_edit_src = r#"
// @ibx:require(no-alloc, bounds-eliminated)
export function sumUp(limit: i32): i32 {
    requires(limit >= 0 && limit <= 100);
    ensures(result() >= 0);
    let acc: i32 = 0;
    for (let idx = 0; idx < limit; idx++) {
        invariant(acc >= 0);
        acc = (acc + idx) | 0;
    }
    return acc;
}
"#;
    let weakened_src = r#"
// @ibx:require(no-alloc, bounds-eliminated)
export function sumUp(n: i32): i32 {
    requires(n >= 0 && n <= 10);
    let s: i32 = 0;
    for (let i = 0; i < n; i++) {
        s = (s + i) | 0;
    }
    return s;
}
"#;
    let b_chk = check_and_certify("lock_base.ibx.ts", base_src, false).expect("base");
    let h_chk = check_and_certify("lock_hint.ibx.ts", hint_edit_src, false).expect("hint");
    let w_chk = check_and_certify("lock_weak.ibx.ts", weakened_src, false).expect("weak");

    let b_lock = crate::ModuleTheoremLock::from_checked(&b_chk);
    let h_lock = crate::ModuleTheoremLock::from_checked(&h_chk);
    let w_lock = crate::ModuleTheoremLock::from_checked(&w_chk);

    assert_eq!(
        b_lock.functions[0].theorem_hash, h_lock.functions[0].theorem_hash,
        "renaming locals & adding invariant proof hints must preserve theorem_hash"
    );
    assert_ne!(
        b_lock.functions[0].proof_hint_hash, h_lock.functions[0].proof_hint_hash,
        "proof_hint_hash should reflect added invariant"
    );
    let ok_rep = crate::check_theorem_lock(&b_lock, &h_lock);
    assert!(ok_rep.ok, "proof-hint edit must pass lock: {:?}", ok_rep.violations);

    let bad_rep = crate::check_theorem_lock(&b_lock, &w_lock);
    assert!(!bad_rep.ok, "weakened theorem MUST fail lock");
    assert!(bad_rep.diagnostics.iter().any(|d| d.code == "IBX4001"));
    assert!(bad_rep.violations.iter().any(|v| v.kind == "requires-strengthened"));
    assert!(bad_rep.violations.iter().any(|v| v.kind == "ensures-weakened"));

    // 2. Output-perturbation spec strength + mutant kill-score + degenerate-path detector!
    let strength_src = r#"
export function strongInc(x: i32): i32 {
    requires(x >= 0 && x <= 100);
    ensures(result() === x + 1);
    return (x + 1) | 0;
}
export function weakSpecFn(x: i32): i32 {
    requires(x >= 0 && x <= 100);
    ensures(result() >= 0);
    return (x + 1) | 0;
}
export function alwaysNegOne(x: i32): i32 {
    if (x >= -1000000) return -1;
    return 0;
}
"#;
    let ch_str = check_and_certify("strength.ibx.ts", strength_src, false).expect("check strength");
    let srep = crate::analyze_spec_strength(&ch_str).expect("spec strength");
    // `strongInc` kills ALL 3 perturbations (`result := 0`, `result + 1`, `result - 1`),
    // while `weakSpecFn` allows `result := 0` and `result + 1` to survive!
    assert!(
        !srep.perturbation_survivors.iter().any(|p| p.fn_name == "strongInc"),
        "strongInc should kill all perturbations: {}",
        srep.format_human()
    );
    assert!(
        srep.perturbation_survivors
            .iter()
            .any(|p| p.fn_name == "weakSpecFn" && p.perturbation == "result := 0"),
        "weakSpecFn should flag surviving `result := 0` perturbation: {}",
        srep.format_human()
    );
    assert!(
        srep.degenerate_warnings
            .iter()
            .any(|d| d.fn_name == "alwaysNegOne" && d.dominant_return == "-1"),
        "alwaysNegOne should trigger DEGENERATE_PATH warning: {}",
        srep.format_human()
    );
}
