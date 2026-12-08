//! Fast boundary + deterministic PRNG falsifier and counterexample classifier (`LLP 0020.005` Milestone 3).
//!
//! Executes `--contracts=check` JS over boundary & coupled random vectors (default 50 ms budget),
//! minimizes any failing input into a directly runnable `*.cex.test.ts` test, and classifies
//! Tier 1 residual obligations into:
//! - `IBX3001 [CONFIRMED_BUG]`: concrete input fails a contract/trap from function entry
//! - `IBX3002 [WEAK_INVARIANT]`: entry execution passed all tested vectors; loop invariant / requires needs strengthening

use std::fmt::Write as _;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

static FALSIFY_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

use crate::CheckedModule;
use crate::diag::{Diagnostic, Severity, push_json_str};
use crate::emit_js::{JsEmitOptions, emit_js};
use crate::ir::{BinOp, ContractKind, ContractMode, Expr, ExprKind, Function, Module, Stmt, UnOp};
use crate::types::{TaKind, Ty};
use crate::verify_t1::ObligationStatus;

#[derive(Clone, Debug)]
pub struct FalsifyOptions {
    /// Time budget per module in milliseconds (default: 50 ms).
    pub budget_ms: u64,
    /// Maximum random + boundary vectors tested per function (default: 256).
    pub max_vectors_per_fn: usize,
    /// Deterministic PRNG seed.
    pub seed: u64,
    /// Optional module import path written into generated `*.cex.test.ts` snippets.
    pub import_specifier: Option<String>,
}

impl Default for FalsifyOptions {
    fn default() -> Self {
        Self {
            budget_ms: 50,
            max_vectors_per_fn: 256,
            seed: 0x1B3F_2026,
            import_specifier: None,
        }
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum FindingKind {
    ConfirmedBug,
    InvariantTooStrong,
    WeakInvariant,
    NoCounterexampleFound,
}

#[derive(Clone, Debug)]
pub struct FalsifyFinding {
    pub kind: FindingKind,
    pub fn_name: String,
    pub trap_message: String,
    pub args_display: String,
    pub cex_test_ts: String,
    pub vectors_tested: usize,
    pub skipped_requires: usize,
}

#[derive(Clone, Debug)]
pub struct FalsifyReport {
    pub ok: bool,
    pub elapsed_ms: u64,
    pub findings: Vec<FalsifyFinding>,
    pub diagnostics: Vec<Diagnostic>,
}

impl FalsifyReport {
    pub fn format_human(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "ibex-ts falsify: {} ({} ms, {} finding(s))",
            if self.ok { "PASS" } else { "FAIL" },
            self.elapsed_ms,
            self.findings.len()
        );
        for f in &self.findings {
            let tag = match f.kind {
                FindingKind::ConfirmedBug => "IBX3001 [CONFIRMED_BUG]",
                FindingKind::InvariantTooStrong => "IBX3004 [INVARIANT_TOO_STRONG]",
                FindingKind::WeakInvariant => "IBX3002 [WEAK_INVARIANT]",
                FindingKind::NoCounterexampleFound => "IBX3002 [NO_COUNTEREXAMPLE_FOUND]",
            };
            let _ = writeln!(
                out,
                "  {tag} fn `{}`: {} (tested={}, skipped_requires={})",
                f.fn_name, f.trap_message, f.vectors_tested, f.skipped_requires
            );
            if !f.args_display.is_empty() {
                let _ = writeln!(out, "    minimized args: {}", f.args_display);
            }
            if !f.cex_test_ts.is_empty() {
                out.push_str("    repro (*.cex.test.ts):\n");
                for line in f.cex_test_ts.lines() {
                    let _ = writeln!(out, "      {line}");
                }
            }
        }
        out
    }

    pub fn format_json(&self) -> String {
        let mut out = String::with_capacity(512);
        let _ = write!(
            out,
            "{{\"ok\":{},\"elapsedMs\":{},\"findings\":[",
            self.ok, self.elapsed_ms
        );
        for (i, f) in self.findings.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let code = match f.kind {
                FindingKind::ConfirmedBug => "IBX3001",
                FindingKind::InvariantTooStrong => "IBX3004",
                FindingKind::WeakInvariant | FindingKind::NoCounterexampleFound => "IBX3002",
            };
            let cls = match f.kind {
                FindingKind::ConfirmedBug => "CONFIRMED_BUG",
                FindingKind::InvariantTooStrong => "INVARIANT_TOO_STRONG",
                FindingKind::WeakInvariant => "WEAK_INVARIANT",
                FindingKind::NoCounterexampleFound => "NO_COUNTEREXAMPLE_FOUND",
            };
            out.push_str("{\"code\":\"");
            out.push_str(code);
            out.push_str("\",\"classification\":\"");
            out.push_str(cls);
            out.push_str("\",\"fn\":");
            push_json_str(&mut out, &f.fn_name);
            out.push_str(",\"message\":");
            push_json_str(&mut out, &f.trap_message);
            out.push_str(",\"args\":");
            push_json_str(&mut out, &f.args_display);
            out.push_str(",\"cexTestTs\":");
            push_json_str(&mut out, &f.cex_test_ts);
            let _ = write!(
                out,
                ",\"vectorsTested\":{},\"skippedRequires\":{}}}",
                f.vectors_tested, f.skipped_requires
            );
        }
        out.push_str("]}");
        out
    }
}

/// Run the fast boundary + random falsifier on all eligible functions of `checked`,
/// minimizing counterexamples and classifying Tier 1 residual obligations.
pub fn falsify_module(checked: &CheckedModule, opts: &FalsifyOptions) -> Result<FalsifyReport, String> {
    let t0 = Instant::now();
    let module = &checked.module;
    let mut js = String::from("const __ibxOrigLog = console.log.bind(console);\nconst print = () => {};\nconsole.log = () => {};\n");
    let raw_js = emit_js(
        module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: false,
            contracts: ContractMode::Check,
            force_checked_bounds: true,
        },
    );
    // Instrument loop backedges with a deterministic per-vector step cap (`LLP 0020.025 §5.1`)
    // so `terminates`-proved loops on extreme `INT32_MAX` seeds finish in < 1 ms without dropping
    // the dynamic prover cross-check oracle.
    // @ref LLP 0020.025#5-pillar-4--bounded---falsify-step-cap--boundary-default-fork-c — bounded falsify loop step cap
    js.push_str("let __ibxSteps = 0;\nfunction __ibxTick() { if (++__ibxSteps > 200000) throw new Error(\"__IBX_STEP_LIMIT__\"); }\n");
    for line in raw_js.lines() {
        js.push_str(line);
        js.push('\n');
        let tr = line.trim_start();
        if (tr.starts_with("for (") || tr.starts_with("while (")) && tr.ends_with('{') {
            js.push_str("  __ibxTick();\n");
        }
    }

    let import_spec = opts.import_specifier.clone().unwrap_or_else(|| {
        let base = module
            .filename
            .rsplit(['/', '\\'])
            .next()
            .unwrap_or("module.ibx.ts");
        let stem = base
            .strip_suffix(".ibx.ts")
            .or_else(|| base.strip_suffix(".ts"))
            .unwrap_or(base);
        format!("./{stem}.mjs")
    });

    // Build function descriptors for all fuzzable functions (scalars + TypedArrays + BytesView/StrSlice).
    let mut targets = Vec::new();
    for (idx, f) in module.functions.iter().enumerate() {
        if matches!(f.name.as_str(), "main" | "benchMain") && !f.exported {
            continue;
        }
        let all_supported = f.params.iter().all(|&pid| {
            matches!(
                f.locals[pid.0 as usize].ty,
                Ty::Bool
                    | Ty::I32
                    | Ty::U32
                    | Ty::I53
                    | Ty::F64
                    | Ty::TypedArray(_)
                    | Ty::BytesView
                    | Ty::StrSlice
            )
        });
        if all_supported {
            targets.push(idx);
        }
    }

    if targets.is_empty() {
        return Ok(FalsifyReport {
            ok: true,
            elapsed_ms: t0.elapsed().as_millis() as u64,
            findings: Vec::new(),
            diagnostics: Vec::new(),
        });
    }

    js.push_str("\n// === ibex-ts --falsify driver (LLP 0020.005) ===\n");
    let _ = writeln!(js, "const __ibxFalsifySeed = {}n;", opts.seed | 1);
    let _ = writeln!(js, "const __ibxFalsifyBudgetMs = {};", opts.budget_ms.max(5));
    let _ = writeln!(js, "const __ibxFalsifyMaxVec = {};", opts.max_vectors_per_fn.max(16));
    js.push_str(FALSIFY_DRIVER_JS);
    js.push_str("const __ibxTargets = [\n");
    for &fi in &targets {
        let f = &module.functions[fi];
        let (ex_i32, ex_u32, ex_i53, ex_f64) = extract_requires_seeds(module, f);
        let terminates_proved = checked
            .report
            .fn_terminates_proved
            .get(fi)
            .copied()
            .unwrap_or(false);
        let _ = write!(
            js,
            "  {{ name: {:?}, fn: {}, terminatesProved: {}, params: [",
            f.name, f.name, terminates_proved
        );
        for (pi, &pid) in f.params.iter().enumerate() {
            if pi > 0 {
                js.push_str(", ");
            }
            let p = &f.locals[pid.0 as usize];
            let kind = js_param_kind(p.ty);
            let _ = write!(js, "{{ name: {:?}, kind: {:?} }}", p.name, kind);
        }
        let _ = writeln!(
            js,
            "], extraI32: {ex_i32:?}, extraU32: {ex_u32:?}, extraI53: {ex_i53:?}, extraF64: {ex_f64:?} }},"
        );
    }
    js.push_str("];\n");
    js.push_str("__ibxOrigLog(JSON.stringify(__ibxRunFalsify(__ibxTargets)));\n");

    let seq = FALSIFY_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_path = std::env::temp_dir().join(format!(
        "ibx_falsify_{}_{}_{}.mjs",
        std::process::id(),
        opts.seed,
        seq
    ));
    std::fs::write(&tmp_path, &js).map_err(|e| format!("failed to write falsify harness: {e}"))?;

    let mut child = Command::new("node")
        .arg(&tmp_path)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn node for --falsify: {e}"))?;

    let hard_deadline = Instant::now() + Duration::from_millis((opts.budget_ms * 10).max(2_000));
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) => {
                if Instant::now() >= hard_deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = std::fs::remove_file(&tmp_path);
                    return Err("falsifier exceeded hard wall-clock deadline (possible infinite loop)".to_owned());
                }
                std::thread::sleep(Duration::from_millis(2));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = std::fs::remove_file(&tmp_path);
                return Err(format!("falsifier wait error: {e}"));
            }
        }
    }
    let output = child
        .wait_with_output()
        .map_err(|e| format!("falsifier output error: {e}"))?;
    let _ = std::fs::remove_file(&tmp_path);

    if !output.status.success() {
        return Err(format!(
            "falsifier harness failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let raw_json = String::from_utf8_lossy(&output.stdout);
    let parsed = parse_falsify_results(raw_json.trim())?;

    let mut findings = Vec::new();
    let mut diagnostics = Vec::new();
    let mut any_bug = false;

    for mut res in parsed {
        let fn_entry = module
            .functions
            .iter()
            .position(|f| f.name == res.name)
            .and_then(|fi| checked.report.functions.get(fi))
            .or_else(|| checked.report.functions.iter().find(|f| f.name == res.name));
        res.name = crate::module_scope::strip_ibxm_prefix(&res.name).to_owned();
        let fn_file = fn_entry
            .map_or(module.filename.as_str(), |f| f.file.as_str())
            .to_owned();
        let line = fn_entry.map_or(1, |f| f.line);
        let col = fn_entry.map_or(1, |f| f.col);

        if let Some(trap_msg) = res.bug_msg {
            let is_inv_strong = trap_msg.contains(":invariant]");
            if !is_inv_strong {
                any_bug = true;
            }
            let is_exported = fn_entry.is_some_and(|f| f.exported);
            let cex_ts = if is_exported {
                format!(
                    "// Minimized counterexample generated by ibex-ts --falsify (LLP 0020.005)\n// Failing trap: {trap_msg}\nimport {{ {} }} from \"{}\";\n\n{}({});\n",
                    res.name, import_spec, res.name, res.args_expr
                )
            } else {
                format!(
                    "// Minimized counterexample generated by ibex-ts --falsify (LLP 0020.005)\n// Failing trap: {trap_msg}\n// Note: `{}` is a non-exported internal helper; export it to run this snippet standalone.\n{}({});\n",
                    res.name, res.name, res.args_expr
                )
            };
            if is_inv_strong {
                diagnostics.push(Diagnostic {
                    code: "IBX3004",
                    severity: Severity::Error,
                    file: fn_file.clone(),
                    line,
                    col,
                    message: format!(
                        "[INVARIANT_TOO_STRONG] `{}` failed a loop `invariant(...)` on reachable input ({}): {}",
                        res.name, res.args_expr, trap_msg
                    ),
                    why: "A concrete reachable state violated the written `invariant(...)` (either the invariant is too strong or the loop has a bug).".to_owned(),
                    fix_hint: format!("Weaken/fix the `invariant(...)` or fix the loop; repro: `{}({})`.", res.name, res.args_expr),
                    edits: Vec::new(),
                    origin: None,
                });
                any_bug = true;
                findings.push(FalsifyFinding {
                    kind: FindingKind::InvariantTooStrong,
                    fn_name: res.name,
                    trap_message: trap_msg,
                    args_display: res.args_expr,
                    cex_test_ts: cex_ts,
                    vectors_tested: res.tested,
                    skipped_requires: res.skipped_requires,
                });
            } else {
                diagnostics.push(Diagnostic {
                    code: "IBX3001",
                    severity: Severity::Error,
                    file: fn_file.clone(),
                    line,
                    col,
                    message: format!(
                        "[CONFIRMED_BUG] `{}` failed from entry on minimized input ({}): {}",
                        res.name, res.args_expr, trap_msg
                    ),
                    why: "A concrete input satisfying all entry `requires(...)` preconditions triggered a contract violation, internal callee precondition failure, or runtime trap.".to_owned(),
                    fix_hint: format!("Fix the bug or strengthen `requires(...)`; repro: `{}({})`.", res.name, res.args_expr),
                    edits: Vec::new(),
                    origin: None,
                });
                findings.push(FalsifyFinding {
                    kind: FindingKind::ConfirmedBug,
                    fn_name: res.name,
                    trap_message: trap_msg,
                    args_display: res.args_expr,
                    cex_test_ts: cex_ts,
                    vectors_tested: res.tested,
                    skipped_requires: res.skipped_requires,
                });
            }
        } else {
            // Entry execution passed every tested vector! Check if Tier 1 left residual obligations.
            let residuals: Vec<&crate::verify_t1::ObligationRecord> = checked
                .report
                .obligations
                .iter()
                .filter(|o| o.fn_name == res.name && o.status == ObligationStatus::Residual)
                .collect();
            if !residuals.is_empty() && res.tested > res.skipped_requires {
                let first = residuals[0];
                let summary = format!(
                    "{} residual Tier 1 obligation(s) (first: {} `{}` at {}:{}) survived {} valid entry vector(s) (0 counterexamples found)",
                    residuals.len(),
                    first.kind,
                    first.label,
                    first.line,
                    first.col,
                    res.tested - res.skipped_requires
                );
                diagnostics.push(Diagnostic {
                    code: "IBX3002",
                    severity: Severity::Warning,
                    file: first.file.clone(),
                    line: first.line,
                    col: first.col,
                    message: format!("[NO_COUNTEREXAMPLE_FOUND] `{}`: {summary}", res.name),
                    why: "Tier 1 could not discharge this obligation inductively, and bounded falsification found no counterexample (may be a weak invariant, domain limit, or deep edge case).".to_owned(),
                    fix_hint: "Add or strengthen a loop `invariant(...)`, use a structured view, or inspect with `--explain`.".to_owned(),
                    edits: Vec::new(),
                    origin: None,
                });
                findings.push(FalsifyFinding {
                    kind: FindingKind::NoCounterexampleFound,
                    fn_name: res.name,
                    trap_message: summary,
                    args_display: String::new(),
                    cex_test_ts: String::new(),
                    vectors_tested: res.tested,
                    skipped_requires: res.skipped_requires,
                });
            }
        }
    }

    Ok(FalsifyReport {
        ok: !any_bug,
        elapsed_ms: t0.elapsed().as_millis() as u64,
        findings,
        diagnostics,
    })
}

fn extract_requires_seeds(
    module: &Module,
    f: &Function,
) -> (Vec<i32>, Vec<u32>, Vec<i64>, Vec<f64>) {
    #[derive(Default)]
    struct SeedAcc {
        i32s: Vec<i32>,
        u32s: Vec<u32>,
        i53s: Vec<i64>,
        f64s: Vec<f64>,
        seen_i32: std::collections::BTreeSet<i32>,
        seen_u32: std::collections::BTreeSet<u32>,
        seen_i53: std::collections::BTreeSet<i64>,
        seen_f64: std::collections::BTreeSet<u64>,
    }
    impl SeedAcc {
        fn push_i32(&mut self, v: i32) {
            if self.i32s.len() < 32 && self.seen_i32.insert(v) {
                self.i32s.push(v);
            }
        }
        fn push_u32(&mut self, v: u32) {
            if self.u32s.len() < 32 && self.seen_u32.insert(v) {
                self.u32s.push(v);
            }
        }
        fn push_i53(&mut self, v: i64) {
            if self.i53s.len() < 32 && self.seen_i53.insert(v) {
                self.i53s.push(v);
            }
        }
        fn push_f64(&mut self, v: f64) {
            if v.is_finite() && self.f64s.len() < 32 && self.seen_f64.insert(v.to_bits()) {
                self.f64s.push(v);
            }
        }
    }
    fn walk_expr(module: &Module, e: &Expr, acc: &mut SeedAcc, neg: bool, depth: u8) {
        if depth >= 8 {
            return;
        }
        match &e.kind {
            ExprKind::LitI32(v) => {
                let v = if neg { v.wrapping_neg() } else { *v };
                for c in [v, v.saturating_sub(1), v.saturating_add(1), v / 2] {
                    acc.push_i32(c);
                }
            }
            ExprKind::LitU32(v) => {
                for c in [*v, v.saturating_sub(1), v.saturating_add(1), *v / 2] {
                    acc.push_u32(c);
                }
            }
            ExprKind::LitI53(v) => {
                let v = if neg { v.saturating_neg() } else { *v };
                for c in [v, v.saturating_sub(1), v.saturating_add(1), v / 2] {
                    acc.push_i53(c);
                }
            }
            ExprKind::LitF64(v) => {
                let v = if neg { -*v } else { *v };
                for c in [v, v - 1.0, v + 1.0, v * 0.5] {
                    acc.push_f64(c);
                }
            }
            ExprKind::Global(g) => {
                if let Some(gd) = module.globals.get(g.0 as usize)
                    && gd.is_const
                {
                    walk_expr(module, &gd.init, acc, neg, depth + 1);
                }
            }
            ExprKind::Un { op: UnOp::Neg, arg } => {
                walk_expr(module, arg, acc, !neg, depth + 1);
            }
            ExprKind::I53Bin {
                op: BinOp::Sub,
                left,
                right,
                ..
            }
            | ExprKind::Bin {
                op: BinOp::Sub,
                left,
                right,
            } if matches!(left.kind, ExprKind::LitI32(0) | ExprKind::LitI53(0)) => {
                walk_expr(module, right, acc, !neg, depth + 1);
            }
            ExprKind::Bin { left, right, .. }
            | ExprKind::I53Bin { left, right, .. }
            | ExprKind::IntDiv { left, right, .. }
            | ExprKind::IndexGet { buf: left, index: right, .. } => {
                walk_expr(module, left, acc, false, depth + 1);
                walk_expr(module, right, acc, false, depth + 1);
            }
            ExprKind::Un { arg, .. }
            | ExprKind::Cast { arg, .. }
            | ExprKind::RangedCheck { expr: arg, .. } => {
                walk_expr(module, arg, acc, neg, depth + 1);
            }
            ExprKind::Ternary { cond, then_expr, else_expr }
            | ExprKind::Clamp { val: cond, lo: then_expr, hi: else_expr, .. } => {
                walk_expr(module, cond, acc, false, depth + 1);
                walk_expr(module, then_expr, acc, false, depth + 1);
                walk_expr(module, else_expr, acc, false, depth + 1);
            }
            ExprKind::Call { args, .. } | ExprKind::Math { args, .. } => {
                for a in args {
                    walk_expr(module, a, acc, false, depth + 1);
                }
            }
            _ => {}
        }
    }
    fn walk_cmp_expr(module: &Module, e: &Expr, acc: &mut SeedAcc) {
        match &e.kind {
            ExprKind::Bin {
                op: BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge,
                left,
                right,
            } => {
                walk_expr(module, left, acc, false, 0);
                walk_expr(module, right, acc, false, 0);
            }
            ExprKind::Bin { left, right, .. }
            | ExprKind::I53Bin { left, right, .. }
            | ExprKind::IntDiv { left, right, .. } => {
                walk_cmp_expr(module, left, acc);
                walk_cmp_expr(module, right, acc);
            }
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                walk_cmp_expr(module, cond, acc);
                walk_cmp_expr(module, then_expr, acc);
                walk_cmp_expr(module, else_expr, acc);
            }
            ExprKind::Un { arg, .. }
            | ExprKind::Cast { arg, .. }
            | ExprKind::RangedCheck { expr: arg, .. } => walk_cmp_expr(module, arg, acc),
            ExprKind::Call { args, .. } | ExprKind::Math { args, .. } => {
                for a in args {
                    walk_cmp_expr(module, a, acc);
                }
            }
            _ => {}
        }
    }
    fn walk_body_eq(module: &Module, stmts: &[Stmt], acc: &mut SeedAcc) {
        for s in stmts {
            match s {
                Stmt::Let { init, .. }
                | Stmt::Assign { value: init, .. }
                | Stmt::ExprStmt { expr: init, .. }
                | Stmt::Contract { cond: init, .. } => walk_cmp_expr(module, init, acc),
                Stmt::IndexAssign { index, value, .. }
                | Stmt::BinaryWrite { offset: index, value, .. }
                | Stmt::SimdStore { index, value, .. }
                | Stmt::Sha256CompressBlock { src: value, offset: index, .. } => {
                    walk_cmp_expr(module, index, acc);
                    walk_cmp_expr(module, value, acc);
                }
                Stmt::Return { value: Some(v), .. } => walk_cmp_expr(module, v, acc),
                Stmt::If { cond, then_body, else_body, .. } => {
                    walk_cmp_expr(module, cond, acc);
                    walk_body_eq(module, then_body, acc);
                    walk_body_eq(module, else_body, acc);
                }
                Stmt::SwitchInt { arms, default_body, .. } => {
                    for (val, body) in arms {
                        acc.push_i32(*val);
                        if *val >= 0 {
                            acc.push_u32(*val as u32);
                        }
                        walk_body_eq(module, body, acc);
                    }
                    walk_body_eq(module, default_body, acc);
                }
                Stmt::SwitchUnion { arms, default_body, .. } => {
                    for arm in arms {
                        walk_body_eq(module, &arm.body, acc);
                    }
                    walk_body_eq(module, default_body, acc);
                }
                Stmt::ForCounted(cf) => {
                    walk_cmp_expr(module, &cf.init, acc);
                    walk_cmp_expr(module, &cf.limit, acc);
                    walk_body_eq(module, &cf.body, acc);
                }
                Stmt::While { cond, body, .. } => {
                    walk_cmp_expr(module, cond, acc);
                    walk_body_eq(module, body, acc);
                }
                _ => {}
            }
        }
    }
    let mut acc = SeedAcc::default();
    for s in &f.body {
        match s {
            Stmt::Contract { kind: ContractKind::Requires, cond, .. } => {
                walk_expr(module, cond, &mut acc, false, 0);
            }
            Stmt::Contract { kind: ContractKind::Ensures, .. } => {}
            _ => break,
        }
    }
    walk_body_eq(module, &f.body, &mut acc);
    (acc.i32s, acc.u32s, acc.i53s, acc.f64s)
}

fn js_param_kind(ty: Ty) -> &'static str {
    match ty {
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
        _ => "i32",
    }
}

struct RawFnResult {
    name: String,
    tested: usize,
    skipped_requires: usize,
    bug_msg: Option<String>,
    args_expr: String,
}

/// Minimal zero-dependency parser for the flat JSON array printed by `FALSIFY_DRIVER_JS`.
/// Format: one JSON line per result or a flat array of objects with known string/int keys.
fn parse_falsify_results(s: &str) -> Result<Vec<RawFnResult>, String> {
    let bytes = s.as_bytes();
    let mut i = 0;
    let skip_ws = |i: &mut usize| {
        while *i < bytes.len() && bytes[*i].is_ascii_whitespace() {
            *i += 1;
        }
    };
    let parse_str = |i: &mut usize| -> Result<String, String> {
        skip_ws(i);
        if *i >= bytes.len() || bytes[*i] != b'"' {
            return Err(format!("expected '\"' at byte {i}"));
        }
        *i += 1;
        let mut out = String::new();
        while *i < bytes.len() {
            let b = bytes[*i];
            *i += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' && *i < bytes.len() {
                let esc = bytes[*i];
                *i += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    _ => out.push(esc as char),
                }
            } else {
                out.push(b as char);
            }
        }
        Err("unterminated JSON string".to_owned())
    };
    let parse_usize = |i: &mut usize| -> Result<usize, String> {
        skip_ws(i);
        let start = *i;
        while *i < bytes.len() && bytes[*i].is_ascii_digit() {
            *i += 1;
        }
        s[start..*i]
            .parse::<usize>()
            .map_err(|e| format!("bad int at {start}: {e}"))
    };

    skip_ws(&mut i);
    if i >= bytes.len() || bytes[i] != b'[' {
        return Err(format!("unexpected falsifier JSON output: {s}"));
    }
    i += 1;
    let mut results = Vec::new();
    loop {
        skip_ws(&mut i);
        if i < bytes.len() && bytes[i] == b']' {
            break;
        }
        if i >= bytes.len() || bytes[i] != b'{' {
            return Err(format!("expected '{{' at {i}"));
        }
        i += 1;
        let mut r = RawFnResult {
            name: String::new(),
            tested: 0,
            skipped_requires: 0,
            bug_msg: None,
            args_expr: String::new(),
        };
        loop {
            skip_ws(&mut i);
            if i < bytes.len() && bytes[i] == b'}' {
                i += 1;
                break;
            }
            let key = parse_str(&mut i)?;
            skip_ws(&mut i);
            if i >= bytes.len() || bytes[i] != b':' {
                return Err(format!("expected ':' at {i}"));
            }
            i += 1;
            skip_ws(&mut i);
            match key.as_str() {
                "name" => r.name = parse_str(&mut i)?,
                "tested" => r.tested = parse_usize(&mut i)?,
                "skippedRequires" => r.skipped_requires = parse_usize(&mut i)?,
                "argsExpr" => r.args_expr = parse_str(&mut i)?,
                "bugMsg" => {
                    if bytes.get(i..i + 4) == Some(b"null") {
                        i += 4;
                        r.bug_msg = None;
                    } else {
                        r.bug_msg = Some(parse_str(&mut i)?);
                    }
                }
                _ => return Err(format!("unexpected key `{key}`")),
            }
            skip_ws(&mut i);
            if i < bytes.len() && bytes[i] == b',' {
                i += 1;
            }
        }
        results.push(r);
        skip_ws(&mut i);
        if i < bytes.len() && bytes[i] == b',' {
            i += 1;
        }
    }
    Ok(results)
}

const FALSIFY_DRIVER_JS: &str = r#"
let __ibxRng = __ibxFalsifySeed;
function __ibxNextU32() {
  let x = __ibxRng;
  x ^= x << 13n;
  x &= 0xffffffffffffffffn;
  x ^= x >> 7n;
  x ^= x << 17n;
  x &= 0xffffffffffffffffn;
  __ibxRng = x;
  return Number(x & 0xffffffffn) >>> 0;
}
function __ibxPick(arr) { return arr[__ibxNextU32() % arr.length]; }
const __IBX_I32_SEEDS = [0, 1, -1, 2, -2, 3, 7, 16, 2147483647, -2147483648];
const __IBX_U32_SEEDS = [0, 1, 2, 3, 7, 16, 2147483647, 2147483648, 4294967295];
const __IBX_I53_SEEDS = [0, 1, -1, 100, -100, 1000000, 9007199254740991, -9007199254740991];
const __IBX_F64_SEEDS = [0, -0, 1, -1, 0.5, -0.5, 1e12, Infinity, -Infinity, NaN];
const __IBX_CTORS = {
  Float64Array, Float32Array, Int32Array, Uint32Array, Int16Array, Uint16Array, Int8Array, Uint8Array,
};
function __ibxIsArrKind(k) { return Object.prototype.hasOwnProperty.call(__IBX_CTORS, k); }
function __ibxCloneArgs(args, params) {
  return args.map((v, idx) => __ibxIsArrKind(params[idx].kind) ? new __IBX_CTORS[params[idx].kind](v) : v);
}
function __ibxFmtArg(v, kind) {
  if (__ibxIsArrKind(kind)) return "new " + kind + "([" + Array.from(v).join(", ") + "])";
  if (Object.is(v, -0)) return "-0";
  if (Number.isNaN(v)) return "NaN";
  if (v === Infinity) return "Infinity";
  if (v === -Infinity) return "-Infinity";
  return String(v);
}
function __ibxMakeVec(params, round, exI32, exU32, exI53, exF64) {
  const i32Seeds = exI32 && exI32.length ? exI32.concat(__IBX_I32_SEEDS) : __IBX_I32_SEEDS;
  const u32Seeds = exU32 && exU32.length ? exU32.concat(__IBX_U32_SEEDS) : __IBX_U32_SEEDS;
  const i53Seeds = exI53 && exI53.length ? exI53.concat(__IBX_I53_SEEDS) : __IBX_I53_SEEDS;
  const f64Seeds = exF64 && exF64.length ? exF64.concat(__IBX_F64_SEEDS) : __IBX_F64_SEEDS;
  const args = new Array(params.length);
  const arrLens = [];
  for (let i = 0; i < params.length; i++) {
    const k = params[i].kind;
    if (__ibxIsArrKind(k)) {
      const Ctor = __IBX_CTORS[k];
      const len = round < 12 ? (round % 5) : (__ibxNextU32() % 12);
      const a = new Ctor(len);
      for (let j = 0; j < len; j++) {
        // Non-zero randomized fill catches uninitialized `Out<T>` reads!
        if (round % 3 === 0) a[j] = j + 1;
        else if (round % 3 === 1) a[j] = (__ibxNextU32() % 9) - 2;
        else a[j] = __ibxPick([1, -1, 2, 10, 127, 255, 0]);
      }
      args[i] = a;
      arrLens.push(len);
    }
  }
  for (let i = 0; i < params.length; i++) {
    const k = params[i].kind;
    if (__ibxIsArrKind(k)) continue;
    if (k === "bool") { args[i] = (round + i) % 2 === 1; continue; }
    if (k === "i32") {
      if (arrLens.length > 0 && round % 4 === 1) {
        const l = arrLens[0];
        args[i] = __ibxPick([l, l - 1, l + 1, 0, -1]);
      } else if (round < i32Seeds.length) {
        args[i] = i32Seeds[(round + i) % i32Seeds.length];
      } else {
        args[i] = __ibxPick([__ibxPick(i32Seeds), ((__ibxNextU32() % 33) - 16) | 0]);
      }
    } else if (k === "u32") {
      if (arrLens.length > 0 && round % 4 === 1) {
        const l = arrLens[0];
        args[i] = Math.max(0, __ibxPick([l, Math.max(0, l - 1), l + 1, 0])) >>> 0;
      } else if (round < u32Seeds.length) {
        args[i] = u32Seeds[(round + i) % u32Seeds.length];
      } else {
        args[i] = __ibxPick([__ibxPick(u32Seeds), (__ibxNextU32() % 20) >>> 0]);
      }
    } else if (k === "i53") {
      args[i] = round < i53Seeds.length
        ? i53Seeds[(round + i) % i53Seeds.length]
        : __ibxPick([__ibxPick(i53Seeds), (__ibxNextU32() % 1000) - 500]);
    } else if (k === "f64") {
      args[i] = round < f64Seeds.length
        ? f64Seeds[(round + i) % f64Seeds.length]
        : __ibxPick(f64Seeds);
    } else {
      args[i] = 0;
    }
  }
  return args;
}
function __ibxTestOnce(fnName, fn, args, params, terminatesProved) {
  __ibxSteps = 0;
  try {
    fn(...__ibxCloneArgs(args, params));
    return null;
  } catch (e) {
    const msg = e && e.message ? String(e.message) : String(e);
    if (msg === "__IBX_STEP_LIMIT__") {
      return terminatesProved ? "STEP_LIMIT_SKIP" : "falsifier step limit exceeded (possible unbounded loop)";
    }
    const ownReq = "[contract:" + fnName + ":requires]";
    if (
      msg.indexOf(ownReq) !== -1 ||
      msg.indexOf("slab too short") !== -1 ||
      msg.indexOf("bad slab magic") !== -1 ||
      msg.indexOf("bad slab version") !== -1 ||
      msg.indexOf("slab stride") !== -1 ||
      msg.indexOf("slab alignment") !== -1 ||
      msg.indexOf("slab truncated") !== -1 ||
      msg.indexOf("slab bounds") !== -1
    ) {
      return "REQUIRES";
    }
    return msg;
  }
}
function __ibxShrink(fnName, fn, args, params, targetMsg, terminatesProved) {
  let best = __ibxCloneArgs(args, params);
  for (let pass = 0; pass < 3; pass++) {
    let improved = false;
    for (let i = 0; i < params.length; i++) {
      const k = params[i].kind;
      if (__ibxIsArrKind(k)) {
        const cur = best[i];
        if (cur.length > 0) {
          for (const nextLen of [0, Math.floor(cur.length / 2), cur.length - 1]) {
            if (nextLen >= cur.length) continue;
            const cand = __ibxCloneArgs(best, params);
            cand[i] = cur.slice(0, nextLen);
            const r = __ibxTestOnce(fnName, fn, cand, params, terminatesProved);
            if (r && r !== "REQUIRES" && r !== "STEP_LIMIT_SKIP" && r === targetMsg) { best = cand; improved = true; break; }
          }
        }
        const cur2 = best[i];
        for (let j = 0; j < cur2.length; j++) {
          if (cur2[j] !== 0) {
            const cand = __ibxCloneArgs(best, params);
            cand[i][j] = 0;
            const r = __ibxTestOnce(fnName, fn, cand, params, terminatesProved);
            if (r && r !== "REQUIRES" && r !== "STEP_LIMIT_SKIP" && r === targetMsg) { best = cand; improved = true; }
          }
        }
      } else if (k === "i32" || k === "u32" || k === "i53") {
        const v = best[i];
        if (v === 0) continue;
        const tries = k === "u32"
          ? [0, Math.floor(v / 2), v - 1]
          : [0, Math.trunc(v / 2), v > 0 ? v - 1 : v + 1];
        for (const tv of tries) {
          if (tv === v) continue;
          const cand = __ibxCloneArgs(best, params);
          cand[i] = tv;
          const r = __ibxTestOnce(fnName, fn, cand, params, terminatesProved);
          if (r && r !== "REQUIRES" && r !== "STEP_LIMIT_SKIP" && r === targetMsg) { best = cand; improved = true; break; }
        }
      }
    }
    if (!improved) break;
  }
  return best;
}
function __ibxRunFalsify(targets) {
  const out = [];
  for (const t of targets) {
    let tested = 0, skippedRequires = 0, bugMsg = null, argsExpr = "";
    // Deterministic execution-count budget (independent of machine wall clock).
    const maxVec = t.params.length === 0 ? 1 : __ibxFalsifyMaxVec;
    for (let r = 0; r < maxVec; r++) {
      const args = __ibxMakeVec(t.params, r, t.extraI32, t.extraU32, t.extraI53, t.extraF64);
      tested++;
      const res = __ibxTestOnce(t.name, t.fn, args, t.params, t.terminatesProved);
      if (res === "REQUIRES" || res === "STEP_LIMIT_SKIP") { skippedRequires++; continue; }
      if (res !== null) {
        const minArgs = __ibxShrink(t.name, t.fn, args, t.params, res, t.terminatesProved);
        bugMsg = res;
        argsExpr = minArgs.map((v, idx) => __ibxFmtArg(v, t.params[idx].kind)).join(", ");
        break;
      }
    }
    out.push({ name: t.name, tested, skippedRequires, bugMsg, argsExpr });
  }
  return out;
}
"#;
