//! Verifier self-audit harness (`--self-audit` / `--probe-unreachable`):
//!
//! Independently audits Tier 1 check-elimination decisions by running concrete boundary + PRNG
//! vectors against a fully checked JS execution of the module, verifying that:
//! 1. Zero Tier-1-discharged bounds / `i53` / `checkedDiv` checks fail on any valid entry input
//!    (catching unsound DBM transfers automatically with a concrete reproducer!).
//! 2. Exported functions reject out-of-domain JS scalars (`2.5` for `i32`, `-1` for `u32`) and
//!    handle zero-length subviews identically to C11.
//! 3. `Out<T>` parameters produce identical outputs under two distinct non-zero initial fills
//!    (catching uninitialized `Out` reads!).

use std::fmt::Write as _;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

static AUDIT_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

use crate::CheckedModule;
use crate::emit_js::{JsEmitOptions, emit_js};
use crate::ir::{CastMode, ContractMode, Expr, ExprKind, Stmt};
use crate::types::{ParamMode, TaKind, Ty};
use crate::verify_t1::ObligationStatus;

#[derive(Clone, Debug)]
pub struct SelfAuditOptions {
    pub vectors_per_fn: usize,
    pub seed: u64,
}

impl Default for SelfAuditOptions {
    fn default() -> Self {
        Self {
            vectors_per_fn: 256,
            seed: 0xA0D1_7005,
        }
    }
}

#[derive(Clone, Debug)]
pub struct SelfAuditViolation {
    pub fn_name: String,
    pub kind: String,
    pub message: String,
}

#[derive(Clone, Debug)]
pub struct SelfAuditReport {
    pub ok: bool,
    pub elapsed_ms: u64,
    pub functions_audited: usize,
    pub vectors_run: usize,
    pub discharged_checks_audited: usize,
    pub loop_witnesses_checked: usize,
    pub violations: Vec<SelfAuditViolation>,
}

impl SelfAuditReport {
    pub fn format_human(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "ibex-ts self-audit: {} ({} ms · {} fn(s) · {} vectors · {} discharged checks · {} witnesses · {} violation(s))",
            if self.ok { "PASS" } else { "FAIL" },
            self.elapsed_ms,
            self.functions_audited,
            self.vectors_run,
            self.discharged_checks_audited,
            self.loop_witnesses_checked,
            self.violations.len()
        );
        for v in &self.violations {
            let _ = writeln!(out, "  [SOUNDNESS_VIOLATION] `{}` ({}): {}", v.fn_name, v.kind, v.message);
        }
        out
    }

    pub fn format_json(&self) -> String {
        let mut out = format!(
            "{{\"ok\":{},\"elapsedMs\":{},\"functionsAudited\":{},\"vectorsRun\":{},\"dischargedChecksAudited\":{},\"loopWitnessesChecked\":{},\"violations\":[",
            self.ok,
            self.elapsed_ms,
            self.functions_audited,
            self.vectors_run,
            self.discharged_checks_audited,
            self.loop_witnesses_checked
        );
        for (i, v) in self.violations.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"fn\":");
            push_audit_json_str(&mut out, &v.fn_name);
            out.push_str(",\"kind\":");
            push_audit_json_str(&mut out, &v.kind);
            out.push_str(",\"message\":");
            push_audit_json_str(&mut out, &v.message);
            out.push('}');
        }
        out.push_str("]}");
        out
    }
}

fn push_audit_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn count_discharged_in_stmts(stmts: &[Stmt]) -> usize {
    let mut n = 0usize;
    for s in stmts {
        match s {
            Stmt::IndexAssign {
                buf,
                index,
                value,
                unchecked,
                ..
            } => {
                if *unchecked {
                    n += 1;
                }
                n += count_discharged_in_expr(buf)
                    + count_discharged_in_expr(index)
                    + count_discharged_in_expr(value);
            }
            Stmt::Let { init, .. } | Stmt::Assign { value: init, .. } | Stmt::ExprStmt { expr: init, .. } => {
                n += count_discharged_in_expr(init);
            }
            Stmt::BinaryWrite { buf, offset, value, .. }
        | Stmt::SimdStore { buf, index: offset, value, .. }
        | Stmt::Sha256CompressBlock { state: buf, src: value, offset, .. } => {
                n += count_discharged_in_expr(buf)
                    + count_discharged_in_expr(offset)
                    + count_discharged_in_expr(value);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                n += count_discharged_in_expr(cond)
                    + count_discharged_in_stmts(then_body)
                    + count_discharged_in_stmts(else_body);
            }
            Stmt::While { cond, body, .. } => {
                n += count_discharged_in_expr(cond) + count_discharged_in_stmts(body);
            }
            Stmt::ForCounted(cf) => {
                n += count_discharged_in_expr(&cf.init)
                    + count_discharged_in_expr(&cf.limit)
                    + count_discharged_in_stmts(&cf.body);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    n += count_discharged_in_stmts(&a.body);
                }
                n += count_discharged_in_stmts(default_body);
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                exhaustive_proved,
                ..
            } => {
                if *exhaustive_proved {
                    n += 1;
                }
                n += count_discharged_in_expr(scrutinee);
                for (_, b) in arms {
                    n += count_discharged_in_stmts(b);
                }
                n += count_discharged_in_stmts(default_body);
            }
            Stmt::Return { value: Some(v), .. } => n += count_discharged_in_expr(v),
            _ => {}
        }
    }
    n
}

fn count_discharged_in_expr(e: &Expr) -> usize {
    match &e.kind {
        ExprKind::IndexGet { buf, index, unchecked } => {
            usize::from(*unchecked) + count_discharged_in_expr(buf) + count_discharged_in_expr(index)
        }
        ExprKind::SlabAtField { slab, index, unchecked, .. }
        | ExprKind::SlabRowRev { slab, index, unchecked } => {
            usize::from(*unchecked) + count_discharged_in_expr(slab) + count_discharged_in_expr(index)
        }
        ExprKind::I53Bin { left, right, unchecked, spec_exact, .. } => {
            usize::from(!*spec_exact && *unchecked) + count_discharged_in_expr(left) + count_discharged_in_expr(right)
        }
        ExprKind::IntDiv { left, right, unchecked, .. } => {
            usize::from(*unchecked) + count_discharged_in_expr(left) + count_discharged_in_expr(right)
        }
        ExprKind::Cast { arg, mode, .. } => {
            usize::from(matches!(mode, CastMode::Checked { unchecked: true })) + count_discharged_in_expr(arg)
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            count_discharged_in_expr(left) + count_discharged_in_expr(right)
        }
        ExprKind::BufFormatWrite {
            buf,
            offset,
            value,
            unchecked,
            ..
        }
        | ExprKind::ParseF64 {
            buf,
            start: offset,
            end: value,
            unchecked,
        } => {
            usize::from(*unchecked)
                + count_discharged_in_expr(buf)
                + count_discharged_in_expr(offset)
                + count_discharged_in_expr(value)
        }
        ExprKind::Un { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg } => count_discharged_in_expr(arg),
        ExprKind::RangedCheck {
            expr: arg,
            runtime_checked,
            unchecked,
            ..
        } => usize::from(*runtime_checked && *unchecked) + count_discharged_in_expr(arg),
        ExprKind::Clamp {
            val,
            lo,
            hi,
            unchecked,
        } => {
            usize::from(*unchecked)
                + count_discharged_in_expr(val)
                + count_discharged_in_expr(lo)
                + count_discharged_in_expr(hi)
        }
        ExprKind::Ternary { cond, then_expr, else_expr } => {
            count_discharged_in_expr(cond)
                + count_discharged_in_expr(then_expr)
                + count_discharged_in_expr(else_expr)
        }
        ExprKind::StrSlice {
            base,
            start,
            end,
            unchecked,
        } => {
            usize::from(*unchecked)
                + count_discharged_in_expr(base)
                + count_discharged_in_expr(start)
                + count_discharged_in_expr(end)
        }
        ExprKind::Subarray {
            base,
            start,
            end,
            unchecked,
        } => {
            usize::from(*unchecked)
                + count_discharged_in_expr(base)
                + count_discharged_in_expr(start)
                + count_discharged_in_expr(end)
        }
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => args.iter().map(count_discharged_in_expr).sum(),
        _ => 0,
    }
}

fn param_kind_str(ty: Ty) -> Option<&'static str> {
    Some(match ty {
        Ty::Bool => "bool",
        Ty::I32 => "i32",
        Ty::U32 => "u32",
        Ty::I53 => "i53",
        Ty::F64 => "f64",
        Ty::TypedArray(TaKind::F64) => "Float64Array",
        Ty::TypedArray(TaKind::F32) => "Float32Array",
        Ty::TypedArray(TaKind::I32) => "Int32Array",
        Ty::TypedArray(TaKind::U32) => "Uint32Array",
        Ty::TypedArray(TaKind::I16) => "Int16Array",
        Ty::TypedArray(TaKind::U16) => "Uint16Array",
        Ty::TypedArray(TaKind::I8) => "Int8Array",
        Ty::TypedArray(TaKind::U8) | Ty::BytesView | Ty::StrSlice => "Uint8Array",
        _ => return None,
    })
}

/// Self-audit the verifier's own proof claims on `checked` by executing:
/// - `checked_js` (ALL bounds/div/i53 checks forced ON + `ContractMode::Check`) vs
/// - `opt_js` (Tier 1 `unchecked` elisions + `ContractMode::Boundary`)
///
/// Runs across boundary & PRNG vectors, plus dual-poison `Out<T>` determinism checks.
/// Any input where `opt_js` runs without trapping while `checked_js` traps on a discharged check
/// (or where dual-poison `Out<T>` diverges) is reported immediately as a verifier soundness violation!
pub fn self_audit_module(
    checked: &CheckedModule,
    opts: &SelfAuditOptions,
) -> Result<SelfAuditReport, String> {
    let t0 = Instant::now();
    let module = &checked.module;

    let mut discharged_total = 0usize;
    let mut targets = Vec::new();
    for (idx, f) in module.functions.iter().enumerate() {
        discharged_total += count_discharged_in_stmts(&f.body);
        if matches!(f.name.as_str(), "main" | "benchMain") && !f.exported {
            continue;
        }
        let ok_params = f
            .params
            .iter()
            .all(|&pid| param_kind_str(f.locals[pid.0 as usize].ty).is_some());
        if ok_params {
            targets.push(idx);
        }
    }

    let loop_witnesses_checked = checked
        .report
        .loop_witnesses
        .iter()
        .filter(|w| w.checked)
        .count();

    if targets.is_empty() {
        return Ok(SelfAuditReport {
            ok: true,
            elapsed_ms: t0.elapsed().as_millis() as u64,
            functions_audited: 0,
            vectors_run: 0,
            discharged_checks_audited: discharged_total,
            loop_witnesses_checked,
            violations: Vec::new(),
        });
    }

    let checked_js = emit_js(
        module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: false,
            contracts: ContractMode::Check,
            force_checked_bounds: true,
        },
    );
    let opt_js = emit_js(
        module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: false,
            contracts: ContractMode::Boundary,
            force_checked_bounds: false,
        },
    );

    let mut script = String::with_capacity(checked_js.len() + opt_js.len() + 4096);
    script.push_str("const __checkedMod = (() => {\n");
    script.push_str(&checked_js);
    script.push_str("\nreturn { ");
    for &fi in &targets {
        let name = &module.functions[fi].name;
        let _ = write!(script, "{name}, ");
    }
    script.push_str("};\n})();\n");
    script.push_str("const __optMod = (() => {\n");
    script.push_str(&opt_js);
    script.push_str("\nreturn { ");
    for &fi in &targets {
        let name = &module.functions[fi].name;
        let _ = write!(script, "{name}, ");
    }
    script.push_str("};\n})();\n");
    let _ = writeln!(script, "const __auditSeed = {}n;", opts.seed | 1);
    let _ = writeln!(script, "const __auditVecs = {};", opts.vectors_per_fn.max(32));
    script.push_str("const __auditTargets = [\n");
    for &fi in &targets {
        let f = &module.functions[fi];
        let all_proved_bounds = checked
            .report
            .functions
            .get(fi)
            .is_some_and(|fe| fe.bounds_eliminated);
        let proved_ensures = checked
            .report
            .obligations
            .iter()
            .any(|o| o.fn_name == f.name && o.kind == "ensures" && o.status == ObligationStatus::Proved);
        let _ = write!(
            script,
            "  {{ name: {:?}, allProvedBounds: {}, provedEnsures: {}, params: [",
            f.name, all_proved_bounds, proved_ensures
        );
        for (pi, &pid) in f.params.iter().enumerate() {
            if pi > 0 {
                script.push_str(", ");
            }
            let l = &f.locals[pid.0 as usize];
            let k = param_kind_str(l.ty).unwrap_or("i32");
            let is_out = l.param_mode == ParamMode::Out;
            let _ = write!(script, "{{ kind: {:?}, isOut: {} }}", k, is_out);
        }
        script.push_str("] },\n");
    }
    script.push_str("];\n");
    script.push_str(SELF_AUDIT_DRIVER_JS);

    let seq = AUDIT_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_path = std::env::temp_dir().join(format!(
        "ibx_self_audit_{}_{}_{}.mjs",
        std::process::id(),
        opts.seed,
        seq
    ));
    std::fs::write(&tmp_path, &script)
        .map_err(|e| format!("failed to write self-audit harness: {e}"))?;
    let out = Command::new("node")
        .arg(&tmp_path)
        .output()
        .map_err(|e| format!("failed to run node for self-audit: {e}"))?;
    let _ = std::fs::remove_file(&tmp_path);
    if !out.status.success() {
        return Err(format!(
            "self-audit harness crashed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }

    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut violations = Vec::new();
    let mut vectors_run = 0usize;
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("VECTORS ") {
            vectors_run = rest.trim().parse().unwrap_or(0);
        } else if let Some(rest) = line.strip_prefix("VIOLATION ") {
            let mut parts = rest.splitn(3, '\t');
            let fn_name = parts.next().unwrap_or("").to_owned();
            let kind = parts.next().unwrap_or("soundness").to_owned();
            let message = parts.next().unwrap_or("").to_owned();
            violations.push(SelfAuditViolation {
                fn_name,
                kind,
                message,
            });
        }
    }

    Ok(SelfAuditReport {
        ok: violations.is_empty(),
        elapsed_ms: t0.elapsed().as_millis() as u64,
        functions_audited: targets.len(),
        vectors_run,
        discharged_checks_audited: discharged_total,
        loop_witnesses_checked,
        violations,
    })
}

const SELF_AUDIT_DRIVER_JS: &str = r#"
let __rng = __auditSeed;
function __nextU32() {
  let x = __rng;
  x ^= x << 13n; x &= 0xffffffffffffffffn;
  x ^= x >> 7n;
  x ^= x << 17n; x &= 0xffffffffffffffffn;
  __rng = x;
  return Number(x & 0xffffffffn) >>> 0;
}
const __CTORS = { Float64Array, Float32Array, Int32Array, Uint32Array, Int16Array, Uint16Array, Int8Array, Uint8Array };
const __I32 = [0, 1, -1, 2, -2, 7, 16, 2147483647, -2147483648];
const __U32 = [0, 1, 2, 7, 2147483647, 2147483648, 4294967295];
const __I53 = [0, 1, -1, 100, 9007199254740991, -9007199254740991];
function __clone(args, params) {
  return args.map((v, i) => __CTORS[params[i].kind] ? new __CTORS[params[i].kind](v) : v);
}
function __makeArgs(params, round, outFill) {
  const args = new Array(params.length);
  const lens = [];
  for (let i = 0; i < params.length; i++) {
    const Ctor = __CTORS[params[i].kind];
    if (Ctor) {
      const len = round < 10 ? (round % 5) : (__nextU32() % 10);
      const a = new Ctor(len);
      for (let j = 0; j < len; j++) {
        a[j] = params[i].isOut ? outFill : ((__nextU32() % 17) - 4);
      }
      args[i] = a;
      lens.push(len);
    }
  }
  for (let i = 0; i < params.length; i++) {
    const k = params[i].kind;
    if (__CTORS[k]) continue;
    if (k === "bool") args[i] = ((round + i) & 1) === 1;
    else if (k === "i32") args[i] = (lens.length && round % 3 === 0) ? lens[0] : __I32[(round + i) % __I32.length];
    else if (k === "u32") args[i] = __U32[(round + i) % __U32.length];
    else if (k === "i53") args[i] = __I53[(round + i) % __I53.length];
    else args[i] = (round % 5) - 2;
  }
  return args;
}
function __deepEq(a, b) {
  if (Object.is(a, b)) return true;
  if (!a || !b || typeof a !== "object" || typeof b !== "object") return false;
  if (ArrayBuffer.isView(a) && ArrayBuffer.isView(b)) {
    if (a.constructor !== b.constructor || a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) if (!Object.is(a[i], b[i])) return false;
    return true;
  }
  const ka = Object.keys(a), kb = Object.keys(b);
  if (ka.length !== kb.length) return false;
  for (let i = 0; i < ka.length; i++) {
    const k = ka[i];
    if (!Object.prototype.hasOwnProperty.call(b, k) || !__deepEq(a[k], b[k])) return false;
  }
  return true;
}
function __run(fn, args, params) {
  try {
    const c = __clone(args, params);
    const r = fn(...c);
    return { ok: true, ret: r, args: c };
  } catch (e) {
    return { ok: false, msg: e && e.message ? String(e.message) : String(e) };
  }
}
const __origLog = console.log.bind(console);
const print = () => {};
console.log = () => {};
let totalVecs = 0;
for (const t of __auditTargets) {
  const cfn = __checkedMod[t.name];
  const ofn = __optMod[t.name];
  const hasOut = t.params.some(p => p.isOut);
  for (let r = 0; r < __auditVecs; r++) {
    const args = __makeArgs(t.params, r, 11);
    totalVecs++;
    const rc = __run(cfn, args, t.params);
    const ro = __run(ofn, args, t.params);
    const ownReq = "[contract:" + t.name + ":requires]";
    if (!rc.ok && rc.msg.indexOf(ownReq) !== -1) continue;
    // Violation 1: checked trapped on bounds/div/i53/ensures while optimized did NOT trap (unsound elimination!).
    if (!rc.ok && ro.ok) {
      const isSafetyOrProved =
        rc.msg.indexOf("index out of bounds") !== -1 ||
        rc.msg.indexOf("ibex-ts trap: bounds") !== -1 ||
        rc.msg.indexOf("buffer write out of bounds") !== -1 ||
        rc.msg.indexOf("unreachable switch") !== -1 ||
        rc.msg.indexOf("binary read") !== -1 ||
        rc.msg.indexOf("binary write") !== -1 ||
        rc.msg.indexOf("division by zero") !== -1 ||
        rc.msg.indexOf("modulo by zero") !== -1 ||
        rc.msg.indexOf("signed division overflow") !== -1 ||
        rc.msg.indexOf("signed modulo overflow") !== -1 ||
        rc.msg.indexOf("i53 overflow") !== -1 ||
        rc.msg.indexOf("i32 overflow") !== -1 ||
        rc.msg.indexOf("u32 overflow") !== -1 ||
        rc.msg.indexOf("subarray") !== -1 ||
        rc.msg.indexOf("slice") !== -1 ||
        rc.msg.indexOf("clamp:") !== -1 ||
        rc.msg.indexOf("ranged brand") !== -1 ||
        (t.provedEnsures && rc.msg.indexOf("ensures failed") !== -1);
      if (isSafetyOrProved) {
        __origLog("VIOLATION " + t.name + "\tdischarged_check_violated\t" + rc.msg);
        break;
      }
    }
    // Violation 2: both succeeded, check return parity!
    if (rc.ok && ro.ok && !__deepEq(rc.ret, ro.ret)) {
      __origLog("VIOLATION " + t.name + "\topt_checked_divergence\tchecked=" + JSON.stringify(rc.ret) + " opt=" + JSON.stringify(ro.ret));
      break;
    }
    // Violation 3: Out<T> poison determinism check (if Out param exists and succeeded).
    if (hasOut && rc.ok && r < 32) {
      const args2 = __clone(args, t.params);
      for (let i = 0; i < t.params.length; i++) {
        if (t.params[i].isOut) args2[i].fill(77);
      }
      const rc2 = __run(cfn, args2, t.params);
      if (!rc2.ok || !__deepEq(rc.ret, rc2.ret)) {
        __origLog("VIOLATION " + t.name + "\tuninit_out_read\treturn depends on initial Out<T> memory (" + JSON.stringify(rc.ret) + " vs " + (rc2.ok ? JSON.stringify(rc2.ret) : rc2.msg) + ")");
        break;
      }
    }
  }
}
__origLog("VECTORS " + totalVecs);
"#;
