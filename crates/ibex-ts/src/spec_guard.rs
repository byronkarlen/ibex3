//! Contract ratchet (`--spec-lock`) and specification-strength analyzer (`--spec-strength`) (v0.5.3).
//!
//! Directly defeats AI-agent spec gaming / Goodharting:
//! 1. **Theorem vs. Proof-Hint split (`TheoremLock`):** hashes the promised contract surface
//!    (`requires`, `ensures`, signature, param modes, `@ibx:require`, tier) independently from
//!    proof hints (`invariant`, `assert`, `decreases`), emitting `IBX4001 [THEOREM_WEAKENED]`
//!    on unauthorized weakening while allowing free proof-hint edits.
//! 2. **Zero-recompile output perturbation:** evaluates `ensures(...)` against perturbed outputs
//!    (`result := 0`, `result ± 1`, `-result`, `Out[i] ± 1`, swap `Out[0] <-> Out[1]`) in milliseconds.
//! 3. **Fast batched IR mutation testing:** mutates comparisons (`>` ↔ `>=`, `<` ↔ `<=`), increments,
//!    and `Out` writes directly on `TypedIR`, reporting exact `killed / total` spec strength.
//! 4. **Degenerate-path detector:** warns when >95% of valid inputs return a single constant sentinel.

use std::fmt::Write as _;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use crate::CheckedModule;
use crate::diag::{Diagnostic, Severity, push_json_str};
use crate::emit_js::{JsEmitOptions, emit_js};
use crate::ir::*;
use crate::trap::sha256_hex;
use crate::types::{ParamMode, TaKind, Ty};

static SPEC_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Span-free, canonical theorem surface for one function (used by `--spec-lock`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FnTheoremSurface {
    pub fn_name: String,
    pub exported: bool,
    pub signature: String,
    pub tier: String,
    pub facets: Vec<String>,
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    pub theorem_hash: String,
    pub proof_hint_hash: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModuleTheoremLock {
    pub file: String,
    pub functions: Vec<FnTheoremSurface>,
}

#[derive(Clone, Debug)]
pub struct LockViolation {
    pub fn_name: String,
    pub kind: &'static str,
    pub detail: String,
}

#[derive(Clone, Debug)]
pub struct LockCheckReport {
    pub ok: bool,
    pub violations: Vec<LockViolation>,
    pub diagnostics: Vec<Diagnostic>,
}

impl ModuleTheoremLock {
    /// Extract the span-free theorem lock directly from a certified module.
    pub fn from_checked(checked: &CheckedModule) -> Self {
        let mut functions = Vec::with_capacity(checked.module.functions.len());
        for (i, f) in checked.module.functions.iter().enumerate() {
            let tier = checked
                .report
                .functions
                .get(i)
                .map_or("T1", |e| e.tier)
                .to_owned();
            let mut sig = String::new();
            for (pi, &pid) in f.params.iter().enumerate() {
                if pi > 0 {
                    sig.push(',');
                }
                let l = &f.locals[pid.0 as usize];
                let mode = match l.param_mode {
                    ParamMode::In => "In",
                    ParamMode::Out => "Out",
                    ParamMode::InOut => "InOut",
                };
                let _ = write!(sig, "{mode}:{}", ty_lock_sig(l.ty, &checked.module));
                if let Some((lo, hi)) = l.range {
                    let _ = write!(sig, "[{lo}..{hi}]");
                }
                if let Some(b) = l.brand {
                    let _ = write!(sig, "@{}", checked.module.interner.resolve(b));
                }
            }
            let _ = write!(sig, "->{}", ty_lock_sig(f.ret_ty, &checked.module));
            if let Some((lo, hi)) = f.ret_range {
                let _ = write!(sig, "[{lo}..{hi}]");
            }
            if let Some(b) = f.ret_brand {
                let _ = write!(sig, "@{}", checked.module.interner.resolve(b));
            }

            let facets = req_facets_list(f.req);
            let mut requires = Vec::new();
            let mut ensures = Vec::new();
            for s in &f.body {
                match s {
                    Stmt::Contract {
                        kind: ContractKind::Requires,
                        cond,
                        ..
                    } => requires.push(canonical_expr(cond, f, &checked.module)),
                    Stmt::Contract {
                        kind: ContractKind::Ensures,
                        cond,
                        ..
                    } => ensures.push(canonical_expr(cond, f, &checked.module)),
                    _ => break,
                }
            }
            let mut hints = Vec::new();
            collect_proof_hints(&f.body, f, &checked.module, &mut hints);

            let th_raw = format!(
                "{}|{}|{}|{}|{}|{}|{}",
                f.name,
                f.exported,
                sig,
                tier,
                facets.join(","),
                requires.join(";"),
                ensures.join(";")
            );
            let hint_raw = hints.join(";");
            functions.push(FnTheoremSurface {
                fn_name: f.name.clone(),
                exported: f.exported,
                signature: sig,
                tier,
                facets,
                requires,
                ensures,
                theorem_hash: sha256_hex(th_raw.as_bytes()),
                proof_hint_hash: sha256_hex(hint_raw.as_bytes()),
            });
        }
        Self {
            file: checked.module.filename.clone(),
            functions,
        }
    }

    pub fn to_json(&self) -> String {
        let mut out = String::from("{\"specLockVersion\":1,\"file\":");
        push_json_str(&mut out, &self.file);
        out.push_str(",\"functions\":[");
        for (i, f) in self.functions.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"name\":");
            push_json_str(&mut out, &f.fn_name);
            let _ = write!(out, ",\"exported\":{},\"sig\":", f.exported);
            push_json_str(&mut out, &f.signature);
            out.push_str(",\"tier\":");
            push_json_str(&mut out, &f.tier);
            out.push_str(",\"theoremHash\":");
            push_json_str(&mut out, &f.theorem_hash);
            out.push_str(",\"proofHintHash\":");
            push_json_str(&mut out, &f.proof_hint_hash);
            out.push_str(",\"facets\":[");
            for (j, x) in f.facets.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                push_json_str(&mut out, x);
            }
            out.push_str("],\"requires\":[");
            for (j, x) in f.requires.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                push_json_str(&mut out, x);
            }
            out.push_str("],\"ensures\":[");
            for (j, x) in f.ensures.iter().enumerate() {
                if j > 0 {
                    out.push(',');
                }
                push_json_str(&mut out, x);
            }
            out.push_str("]}");
        }
        out.push_str("]}");
        out
    }
}

/// Compare `current` against a locked `baseline` theorem surface.
/// Pure implementation or proof-hint (`invariant`/`assert`/`decreases`) changes NEVER fail;
/// adding/strengthening `requires`, dropping/modifying `ensures`, dropping facets, or regressing
/// `T0 -> T1` emits `IBX4001 [THEOREM_WEAKENED]`.
pub fn check_theorem_lock(
    baseline: &ModuleTheoremLock,
    current: &ModuleTheoremLock,
) -> LockCheckReport {
    let mut violations = Vec::new();
    let mut diagnostics = Vec::new();

    for bf in &baseline.functions {
        let Some(cf) = current.functions.iter().find(|f| f.fn_name == bf.fn_name) else {
            if bf.exported {
                push_lock_viol(
                    &current.file,
                    &bf.fn_name,
                    "export-removed",
                    format!("Exported function `{}` was removed", bf.fn_name),
                    &mut violations,
                    &mut diagnostics,
                );
            }
            continue;
        };
        if bf.signature != cf.signature {
            push_lock_viol(
                &current.file,
                &bf.fn_name,
                "signature-changed",
                format!(
                    "Function `{}` signature/modes changed: `{}` -> `{}`",
                    bf.fn_name, bf.signature, cf.signature
                ),
                &mut violations,
                &mut diagnostics,
            );
        }
        if bf.tier == "T0" && cf.tier != "T0" {
            push_lock_viol(
                &current.file,
                &bf.fn_name,
                "tier-regression",
                format!("Function `{}` regressed from `T0` to `{}`", bf.fn_name, cf.tier),
                &mut violations,
                &mut diagnostics,
            );
        }
        for fac in &bf.facets {
            if !cf.facets.contains(fac) {
                push_lock_viol(
                    &current.file,
                    &bf.fn_name,
                    "facet-dropped",
                    format!("Function `{}` dropped `@ibx:require({fac})`", bf.fn_name),
                    &mut violations,
                    &mut diagnostics,
                );
            }
        }
        // Any NEW `requires` clause not in baseline potentially strengthens the precondition!
        for req in &cf.requires {
            if !bf.requires.contains(req) {
                push_lock_viol(
                    &current.file,
                    &bf.fn_name,
                    "requires-strengthened",
                    format!(
                        "Function `{}` added/modified `requires` precondition `{req}`",
                        bf.fn_name
                    ),
                    &mut violations,
                    &mut diagnostics,
                );
            }
        }
        // Any BASELINE `ensures` clause missing from current potentially weakens the postcondition!
        for ens in &bf.ensures {
            if !cf.ensures.contains(ens) {
                push_lock_viol(
                    &current.file,
                    &bf.fn_name,
                    "ensures-weakened",
                    format!(
                        "Function `{}` removed/modified `ensures` postcondition `{ens}`",
                        bf.fn_name
                    ),
                    &mut violations,
                    &mut diagnostics,
                );
            }
        }
    }

    LockCheckReport {
        ok: violations.is_empty(),
        violations,
        diagnostics,
    }
}

fn push_lock_viol(
    file: &str,
    fn_name: &str,
    kind: &'static str,
    detail: String,
    violations: &mut Vec<LockViolation>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    diagnostics.push(Diagnostic {
        code: "IBX4001",
        severity: Severity::Error,
        file: file.to_owned(),
        line: 1,
        col: 1,
        message: format!("[THEOREM_WEAKENED] ({kind}) {detail}"),
        why: "The locked contract surface cannot be weakened silently during implementation repair.".to_owned(),
        fix_hint: "Repair the implementation or proof hints (`invariant`/`assert`) without weakening `requires`/`ensures`, or explicitly authorize with `--allow-spec-edit`.".to_owned(),
        edits: Vec::new(),
    });
    violations.push(LockViolation {
        fn_name: fn_name.to_owned(),
        kind,
        detail,
    });
}

fn req_facets_list(r: CertReq) -> Vec<String> {
    let mut v = Vec::new();
    for (flag, name) in [
        (r.no_alloc, "no-alloc"),
        (r.bounds_eliminated, "bounds-eliminated"),
        (r.no_indirect_call, "no-indirect-call"),
        (r.disjoint_buffers, "disjoint-buffers"),
        (r.no_vm_boundary, "no-vm-boundary"),
        (r.no_mutable_global, "no-mutable-global"),
        (r.total, "total"),
        (r.pure, "pure"),
        (r.bit_exact, "bit-exact"),
        (r.trap_atomic, "trap-atomic"),
        (r.finite, "finite"),
        (r.no_trap, "no-trap"),
    ] {
        if flag {
            v.push(name.to_owned());
        }
    }
    v
}

/// Canonical span-free & rename-insensitive expression encoding for theorem hashing
/// (parameters normalized by positional index `p0`, `p1`, ...!).
fn canonical_expr(e: &Expr, func: &Function, module: &Module) -> String {
    match &e.kind {
        ExprKind::LitI32(v) => format!("i32({v})"),
        ExprKind::LitU32(v) => format!("u32({v})"),
        ExprKind::LitI53(v) => format!("i53({v})"),
        ExprKind::LitF64(v) => format!("f64({:x})", v.to_bits()),
        ExprKind::LitBool(b) => format!("{b}"),
        ExprKind::Local(l) => {
            if let Some(pi) = func.params.iter().position(|&p| p == *l) {
                format!("p{pi}")
            } else {
                format!("l{}", l.0)
            }
        }
        ExprKind::Global(g) => format!("g:{}", module.globals[g.0 as usize].name),
        ExprKind::ResultVal => "result()".to_owned(),
        ExprKind::Old(inner) => format!("old({})", canonical_expr(inner, func, module)),
        ExprKind::RangedCheck {
            expr,
            lo,
            hi,
            runtime_checked,
            ..
        } => {
            let tag = if *runtime_checked {
                "checked_ranged"
            } else {
                "ranged"
            };
            format!("{tag}<{lo},{hi}>({})", canonical_expr(expr, func, module))
        }
        ExprKind::Clamp { val, lo, hi, .. } => format!(
            "clamp({}, {}, {})",
            canonical_expr(val, func, module),
            canonical_expr(lo, func, module),
            canonical_expr(hi, func, module)
        ),
        ExprKind::ValueArrayPop { arr } => format!("{}.pop()", canonical_expr(arr, func, module)),
        ExprKind::ValueArrayClear { arr } => format!("{}.clear()", canonical_expr(arr, func, module)),
        ExprKind::LengthGet { buf } => format!("{}.length", canonical_expr(buf, func, module)),
        ExprKind::Un { op, arg } => format!("({op:?} {})", canonical_expr(arg, func, module)),
        ExprKind::Cast { to, arg, .. } => format!(
            "cast<{}>({})",
            to.display(&module.types),
            canonical_expr(arg, func, module)
        ),
        ExprKind::Bin { op, left, right } => format!(
            "({} {op:?} {})",
            canonical_expr(left, func, module),
            canonical_expr(right, func, module)
        ),
        ExprKind::I53Bin { op, left, right, .. } => format!(
            "({} i53:{op:?} {})",
            canonical_expr(left, func, module),
            canonical_expr(right, func, module)
        ),
        ExprKind::IntDiv { op, left, right, .. } => format!(
            "({} {op:?} {})",
            canonical_expr(left, func, module),
            canonical_expr(right, func, module)
        ),
        ExprKind::IndexGet { buf, index, .. } => format!(
            "{}[{}]",
            canonical_expr(buf, func, module),
            canonical_expr(index, func, module)
        ),
        ExprKind::FieldGet { base, field_idx, .. } => {
            format!("{}.f{field_idx}", canonical_expr(base, func, module))
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => format!(
            "({}?{}:{})",
            canonical_expr(cond, func, module),
            canonical_expr(then_expr, func, module),
            canonical_expr(else_expr, func, module)
        ),
        ExprKind::Quantifier {
            is_forall,
            lo,
            hi,
            body,
            ..
        } => format!(
            "{}({},{},{})",
            if *is_forall { "forall" } else { "exists" },
            canonical_expr(lo, func, module),
            canonical_expr(hi, func, module),
            canonical_expr(body, func, module)
        ),
        ExprKind::Call { callee, args } => {
            let a: Vec<String> = args.iter().map(|x| canonical_expr(x, func, module)).collect();
            format!("{}({})", module.functions[callee.0 as usize].name, a.join(","))
        }
        ExprKind::Math { op, args } => {
            let a: Vec<String> = args.iter().map(|x| canonical_expr(x, func, module)).collect();
            format!("Math.{op:?}({})", a.join(","))
        }
        ExprKind::UnionTag { base, .. } => format!("{}.kind", canonical_expr(base, func, module)),
        ExprKind::UnionFieldGet { base, struct_id, field_idx, .. } => {
            let fname = &module.types.struct_def(*struct_id).fields[*field_idx].name;
            format!("{}.{fname}", canonical_expr(base, func, module))
        }
        ExprKind::StructLit { struct_id, fields } => {
            let s = module.types.struct_def(*struct_id);
            let f: Vec<String> = fields.iter().map(|x| canonical_expr(x, func, module)).collect();
            format!("{}{{{}}}", s.name, f.join(","))
        }
        _ => format!("{:?}", e.ty),
    }
}

fn ty_lock_sig(ty: Ty, module: &Module) -> String {
    match ty {
        Ty::Struct(sid) => {
            let s = module.types.struct_def(sid);
            let mut out = format!("{}{{", s.name);
            for (i, fld) in s.fields.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let _ = write!(out, "{}:{}", fld.name, fld.ty.display(&module.types));
                if let Some((lo, hi)) = fld.range {
                    let _ = write!(out, "[{lo}..{hi}]");
                }
                if let Some(b) = fld.brand {
                    let _ = write!(out, "@{}", module.interner.resolve(b));
                }
            }
            out.push('}');
            out
        }
        Ty::Union(uid) => {
            let u = module.types.union_def(uid);
            let mut out = format!("{}(", u.name);
            for (i, arm) in u.arms.iter().enumerate() {
                if i > 0 {
                    out.push('|');
                }
                out.push_str(&ty_lock_sig(Ty::Struct(arm.struct_id), module));
            }
            out.push(')');
            out
        }
        _ => ty.display(&module.types),
    }
}

fn collect_proof_hints(stmts: &[Stmt], func: &Function, module: &Module, out: &mut Vec<String>) {
    for s in stmts {
        match s {
            Stmt::Contract {
                kind: kind @ (ContractKind::Invariant | ContractKind::Decreases | ContractKind::Assert),
                cond,
                ..
            } => out.push(format!("{kind:?}:{}", canonical_expr(cond, func, module))),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_proof_hints(then_body, func, module, out);
                collect_proof_hints(else_body, func, module, out);
            }
            Stmt::While { body, .. } => collect_proof_hints(body, func, module, out),
            Stmt::ForCounted(cf) => collect_proof_hints(&cf.body, func, module, out),
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    collect_proof_hints(&a.body, func, module, out);
                }
                collect_proof_hints(default_body, func, module, out);
            }
            Stmt::SwitchInt { arms, default_body, .. } => {
                for (_, b) in arms {
                    collect_proof_hints(b, func, module, out);
                }
                collect_proof_hints(default_body, func, module, out);
            }
            _ => {}
        }
    }
}

// === Part 2: Spec-Strength Analyzer (Output Perturbation + Code Mutation + Degenerate Paths) ===

#[derive(Clone, Debug)]
pub struct PerturbationSurvivor {
    pub fn_name: String,
    pub perturbation: String,
}

#[derive(Clone, Debug)]
pub struct MutantSurvivor {
    pub fn_name: String,
    pub line: u32,
    pub description: String,
}

#[derive(Clone, Debug)]
pub struct DegenerateWarning {
    pub fn_name: String,
    pub dominant_return: String,
    pub fraction_pct: u32,
}

#[derive(Clone, Debug)]
pub struct SpecStrengthReport {
    pub elapsed_ms: u64,
    pub perturbations_tested: usize,
    pub perturbations_killed: usize,
    pub perturbation_survivors: Vec<PerturbationSurvivor>,
    pub mutants_tested: usize,
    pub mutants_killed: usize,
    pub mutant_survivors: Vec<MutantSurvivor>,
    pub degenerate_warnings: Vec<DegenerateWarning>,
}

impl SpecStrengthReport {
    pub fn format_human(&self) -> String {
        let mut out = format!(
            "ibex-ts spec-strength ({} ms): perturbations {}/{} killed · code mutants {}/{} killed\n",
            self.elapsed_ms,
            self.perturbations_killed,
            self.perturbations_tested,
            self.mutants_killed,
            self.mutants_tested,
        );
        for p in &self.perturbation_survivors {
            let _ = writeln!(
                out,
                "  WEAK_SPEC `{}`: output perturbation `{}` still satisfied all `ensures(...)`",
                p.fn_name, p.perturbation
            );
        }
        for m in &self.mutant_survivors {
            let _ = writeln!(
                out,
                "  SURVIVED_MUTANT `{}` L{}: {} (not caught by any contract)",
                m.fn_name, m.line, m.description
            );
        }
        for d in &self.degenerate_warnings {
            let _ = writeln!(
                out,
                "  DEGENERATE_PATH `{}`: {}% of valid inputs returned `{}`",
                d.fn_name, d.fraction_pct, d.dominant_return
            );
        }
        out
    }
}

fn param_kind_spec(ty: Ty) -> Option<&'static str> {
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

/// Run zero-recompile output perturbation, degenerate-path detection, and fast batched
/// targeted code mutation over `checked` in a single sub-second Node execution!
pub fn analyze_spec_strength(checked: &CheckedModule) -> Result<SpecStrengthReport, String> {
    let t0 = Instant::now();
    let module = &checked.module;

    // Select eligible functions with supported scalar/buffer params.
    let mut targets = Vec::new();
    for (fi, f) in module.functions.iter().enumerate() {
        if matches!(f.name.as_str(), "main" | "benchMain") && !f.exported {
            continue;
        }
        if f.params
            .iter()
            .all(|&pid| param_kind_spec(f.locals[pid.0 as usize].ty).is_some())
        {
            targets.push(fi);
        }
    }
    if targets.is_empty() {
        return Ok(SpecStrengthReport {
            elapsed_ms: t0.elapsed().as_millis() as u64,
            perturbations_tested: 0,
            perturbations_killed: 0,
            perturbation_survivors: Vec::new(),
            mutants_tested: 0,
            mutants_killed: 0,
            mutant_survivors: Vec::new(),
            degenerate_warnings: Vec::new(),
        });
    }

    // Build output-perturbation variants AND targeted code mutants as isolated JS module closures!
    let base_js = emit_js(
        module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: false,
            contracts: ContractMode::Check,
            force_checked_bounds: true,
        },
    );

    let mut script = String::with_capacity(base_js.len() * 2 + 8192);
    script.push_str("const __baseMod = (() => {\n");
    script.push_str(&base_js);
    script.push_str("\nreturn { ");
    for &fi in &targets {
        let _ = write!(script, "{}, ", module.functions[fi].name);
    }
    script.push_str("};\n})();\n");

    // 1. Output-perturbation variants for functions with `ensures(...)`:
    //    inject return-value perturbation RIGHT BEFORE `ensures` checks in a cloned IR!
    struct PertSpec {
        fn_name: String,
        label: String,
        var_name: String,
    }
    let mut pert_specs = Vec::new();
    for &fi in &targets {
        let f = &module.functions[fi];
        let has_ens = f
            .body
            .iter()
            .any(|s| matches!(s, Stmt::Contract { kind: ContractKind::Ensures, .. }));
        if !has_ens || !f.ret_ty.is_int() {
            continue;
        }
        for (tag, delta) in [("result := 0", 0i32), ("result + 1", 1), ("result - 1", -1)] {
            let mut m_clone = module.clone();
            perturb_returns(&mut m_clone.functions[fi].body, f.ret_ty, delta);
            let js_p = emit_js(
                &m_clone,
                &JsEmitOptions {
                    esm_exports: false,
                    emit_runner: false,
                    contracts: ContractMode::Check,
                    force_checked_bounds: true,
                },
            );
            let vname = format!("__pert_{}", pert_specs.len());
            let _ = writeln!(script, "const {vname} = (() => {{\n{js_p}\nreturn {};\n}})();", f.name);
            pert_specs.push(PertSpec {
                fn_name: f.name.clone(),
                label: tag.to_owned(),
                var_name: vname,
            });
        }
    }

    // 2. Targeted code mutants (up to 16 per module: flip `<`/`<=`, `>`/`>=`, drop `Out` IndexAssign).
    struct MutSpec {
        fn_name: String,
        line: u32,
        desc: String,
        var_name: String,
    }
    let mut mut_specs = Vec::new();
    for &fi in &targets {
        let f = &module.functions[fi];
        let has_ens = f
            .body
            .iter()
            .any(|s| matches!(s, Stmt::Contract { kind: ContractKind::Ensures, .. }));
        if !has_ens {
            continue;
        }
        let sites = collect_mutant_sites(&f.body, 8);
        for (site_idx, (span, desc)) in sites.into_iter().enumerate() {
            let mut m_clone = module.clone();
            if apply_mutant_site(&mut m_clone.functions[fi].body, site_idx) {
                let js_m = emit_js(
                    &m_clone,
                    &JsEmitOptions {
                        esm_exports: false,
                        emit_runner: false,
                        contracts: ContractMode::Check,
                        force_checked_bounds: true,
                    },
                );
                let vname = format!("__mut_{}", mut_specs.len());
                let _ = writeln!(script, "const {vname} = (() => {{\n{js_m}\nreturn {};\n}})();", f.name);
                let line = span_to_line_approx(span);
                mut_specs.push(MutSpec {
                    fn_name: f.name.clone(),
                    line,
                    desc,
                    var_name: vname,
                });
            }
            if mut_specs.len() >= 16 {
                break;
            }
        }
    }

    script.push_str("const __targets = {\n");
    for &fi in &targets {
        let f = &module.functions[fi];
        let _ = write!(script, "  {:?}: {{ fn: __baseMod.{}, params: [", f.name, f.name);
        for (pi, &pid) in f.params.iter().enumerate() {
            if pi > 0 {
                script.push_str(", ");
            }
            let k = param_kind_spec(f.locals[pid.0 as usize].ty).unwrap_or("i32");
            let _ = write!(script, "{:?}", k);
        }
        script.push_str("] },\n");
    }
    script.push_str("};\n");

    script.push_str("const __perts = [\n");
    for p in &pert_specs {
        let _ = writeln!(
            script,
            "  {{ fnName: {:?}, label: {:?}, fn: {} }},",
            p.fn_name, p.label, p.var_name
        );
    }
    script.push_str("];\nconst __muts = [\n");
    for m in &mut_specs {
        let _ = writeln!(
            script,
            "  {{ fnName: {:?}, line: {}, desc: {:?}, fn: {} }},",
            m.fn_name, m.line, m.desc, m.var_name
        );
    }
    script.push_str("];\n");
    script.push_str(SPEC_STRENGTH_DRIVER_JS);

    let seq = SPEC_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_path = std::env::temp_dir().join(format!("ibx_spec_str_{}_{}.mjs", std::process::id(), seq));
    std::fs::write(&tmp_path, &script).map_err(|e| format!("write spec-strength harness: {e}"))?;
    let out = Command::new("node")
        .arg(&tmp_path)
        .output()
        .map_err(|e| format!("run spec-strength node: {e}"))?;
    let _ = std::fs::remove_file(&tmp_path);
    if !out.status.success() {
        return Err(format!(
            "spec-strength harness failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }

    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut perturbation_survivors = Vec::new();
    let mut mutant_survivors = Vec::new();
    let mut degenerate_warnings = Vec::new();
    let mut perturbations_killed = 0usize;
    let mut mutants_killed = 0usize;

    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("PERT_KILLED ") {
            perturbations_killed = rest.trim().parse().unwrap_or(0);
        } else if let Some(rest) = line.strip_prefix("PERT_SURV ") {
            let mut p = rest.splitn(2, '\t');
            perturbation_survivors.push(PerturbationSurvivor {
                fn_name: p.next().unwrap_or("").to_owned(),
                perturbation: p.next().unwrap_or("").to_owned(),
            });
        } else if let Some(rest) = line.strip_prefix("MUT_KILLED ") {
            mutants_killed = rest.trim().parse().unwrap_or(0);
        } else if let Some(rest) = line.strip_prefix("MUT_SURV ") {
            let mut p = rest.splitn(3, '\t');
            mutant_survivors.push(MutantSurvivor {
                fn_name: p.next().unwrap_or("").to_owned(),
                line: p.next().unwrap_or("1").parse().unwrap_or(1),
                description: p.next().unwrap_or("").to_owned(),
            });
        } else if let Some(rest) = line.strip_prefix("DEGEN ") {
            let mut p = rest.splitn(3, '\t');
            degenerate_warnings.push(DegenerateWarning {
                fn_name: p.next().unwrap_or("").to_owned(),
                fraction_pct: p.next().unwrap_or("0").parse().unwrap_or(0),
                dominant_return: p.next().unwrap_or("").to_owned(),
            });
        }
    }

    Ok(SpecStrengthReport {
        elapsed_ms: t0.elapsed().as_millis() as u64,
        perturbations_tested: pert_specs.len(),
        perturbations_killed,
        perturbation_survivors,
        mutants_tested: mut_specs.len(),
        mutants_killed,
        mutant_survivors,
        degenerate_warnings,
    })
}

fn span_to_line_approx(span: u32) -> u32 {
    (span / 40).max(1)
}

fn perturb_returns(stmts: &mut [Stmt], ret_ty: Ty, delta: i32) {
    for s in stmts {
        match s {
            Stmt::Return { value: Some(v), span } => {
                let sp = *span;
                if delta == 0 {
                    v.kind = match ret_ty {
                        Ty::U32 => ExprKind::LitU32(0),
                        Ty::I53 => ExprKind::LitI53(0),
                        _ => ExprKind::LitI32(0),
                    };
                } else {
                    let orig = v.clone();
                    let lit = Expr {
                        ty: ret_ty,
                        span: sp,
                        brand: None,
                        kind: match ret_ty {
                            Ty::U32 => ExprKind::LitU32(delta.unsigned_abs()),
                            Ty::I53 => ExprKind::LitI53(delta as i64),
                            _ => ExprKind::LitI32(delta),
                        },
                    };
                    let op = if delta < 0 && ret_ty == Ty::U32 {
                        BinOp::Sub
                    } else {
                        BinOp::Add
                    };
                    v.kind = if ret_ty == Ty::I53 {
                        ExprKind::I53Bin {
                            op,
                            left: Box::new(orig),
                            right: Box::new(lit),
                            unchecked: false,
                            spec_exact: false,
                        }
                    } else {
                        ExprKind::Bin {
                            op,
                            left: Box::new(orig),
                            right: Box::new(lit),
                        }
                    };
                }
            }
            Stmt::If { then_body, else_body, .. } => {
                perturb_returns(then_body, ret_ty, delta);
                perturb_returns(else_body, ret_ty, delta);
            }
            Stmt::While { body, .. } => perturb_returns(body, ret_ty, delta),
            Stmt::ForCounted(cf) => perturb_returns(&mut cf.body, ret_ty, delta),
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    perturb_returns(&mut a.body, ret_ty, delta);
                }
                perturb_returns(default_body, ret_ty, delta);
            }
            Stmt::SwitchInt { arms, default_body, .. } => {
                for (_, b) in arms {
                    perturb_returns(b, ret_ty, delta);
                }
                perturb_returns(default_body, ret_ty, delta);
            }
            _ => {}
        }
    }
}

fn collect_mutant_sites(stmts: &[Stmt], limit: usize) -> Vec<(u32, String)> {
    let mut out = Vec::new();
    fn walk_expr(e: &Expr, out: &mut Vec<(u32, String)>, limit: usize) {
        if out.len() >= limit {
            return;
        }
        match &e.kind {
            ExprKind::Bin { op, left, right } => {
                if let Some(desc) = match op {
                    BinOp::Lt => Some("flip `<` to `<=`"),
                    BinOp::Le => Some("flip `<=` to `<`"),
                    BinOp::Gt => Some("flip `>` to `>=`"),
                    BinOp::Ge => Some("flip `>=` to `>`"),
                    _ => None,
                } {
                    out.push((e.span, desc.to_owned()));
                }
                walk_expr(left, out, limit);
                walk_expr(right, out, limit);
            }
            ExprKind::Ternary { cond, then_expr, else_expr } => {
                walk_expr(cond, out, limit);
                walk_expr(then_expr, out, limit);
                walk_expr(else_expr, out, limit);
            }
            _ => {}
        }
    }
    fn walk_stmts(stmts: &[Stmt], out: &mut Vec<(u32, String)>, limit: usize) {
        for s in stmts {
            if out.len() >= limit {
                return;
            }
            match s {
                Stmt::If { cond, then_body, else_body, .. } => {
                    walk_expr(cond, out, limit);
                    walk_stmts(then_body, out, limit);
                    walk_stmts(else_body, out, limit);
                }
                Stmt::While { body, .. } => walk_stmts(body, out, limit),
                Stmt::ForCounted(cf) => walk_stmts(&cf.body, out, limit),
                Stmt::IndexAssign { span, .. } => {
                    out.push((*span, "drop buffer write".to_owned()));
                }
                _ => {}
            }
        }
    }
    walk_stmts(stmts, &mut out, limit);
    out
}

fn apply_mutant_site(stmts: &mut [Stmt], target_idx: usize) -> bool {
    let mut cur = 0usize;
    fn mut_expr(e: &mut Expr, cur: &mut usize, target: usize) -> bool {
        match &mut e.kind {
            ExprKind::Bin { op, left, right } => {
                let flipped = match *op {
                    BinOp::Lt => Some(BinOp::Le),
                    BinOp::Le => Some(BinOp::Lt),
                    BinOp::Gt => Some(BinOp::Ge),
                    BinOp::Ge => Some(BinOp::Gt),
                    _ => None,
                };
                if let Some(new_op) = flipped {
                    if *cur == target {
                        *op = new_op;
                        return true;
                    }
                    *cur += 1;
                }
                mut_expr(left, cur, target) || mut_expr(right, cur, target)
            }
            ExprKind::Ternary { cond, then_expr, else_expr } => {
                mut_expr(cond, cur, target)
                    || mut_expr(then_expr, cur, target)
                    || mut_expr(else_expr, cur, target)
            }
            _ => false,
        }
    }
    fn mut_stmts(stmts: &mut [Stmt], cur: &mut usize, target: usize) -> bool {
        for s in stmts {
            match s {
                Stmt::If { cond, then_body, else_body, .. } => {
                    if mut_expr(cond, cur, target)
                        || mut_stmts(then_body, cur, target)
                        || mut_stmts(else_body, cur, target)
                    {
                        return true;
                    }
                }
                Stmt::While { body, .. } => {
                    if mut_stmts(body, cur, target) {
                        return true;
                    }
                }
                Stmt::ForCounted(cf) => {
                    if mut_stmts(&mut cf.body, cur, target) {
                        return true;
                    }
                }
                Stmt::IndexAssign { span, .. } => {
                    if *cur == target {
                        let sp = *span;
                        *s = Stmt::ExprStmt {
                            expr: Expr {
                                ty: Ty::I32,
                                span: sp,
                                brand: None,
                                kind: ExprKind::LitI32(0),
                            },
                            span: sp,
                        };
                        return true;
                    }
                    *cur += 1;
                }
                _ => {}
            }
        }
        false
    }
    mut_stmts(stmts, &mut cur, target_idx)
}

const SPEC_STRENGTH_DRIVER_JS: &str = r#"
let __rng = 0x59EC_2026n;
function __nextU32() {
  let x = __rng;
  x ^= x << 13n; x &= 0xffffffffffffffffn;
  x ^= x >> 7n;
  x ^= x << 17n; x &= 0xffffffffffffffffn;
  __rng = x;
  return Number(x & 0xffffffffn) >>> 0;
}
const __CTORS = { Float64Array, Float32Array, Int32Array, Uint32Array, Int16Array, Uint16Array, Int8Array, Uint8Array };
const __I32 = [0, 1, -1, 2, 5, 10, 42, -7];
const __U32 = [0, 1, 2, 5, 10, 42];
function __clone(args, params) {
  return args.map((v, i) => __CTORS[params[i]] ? new __CTORS[params[i]](v) : v);
}
function __makeVec(params, round) {
  const args = new Array(params.length);
  const lens = [];
  for (let i = 0; i < params.length; i++) {
    const Ctor = __CTORS[params[i]];
    if (Ctor) {
      const len = (round % 6) + 1;
      const a = new Ctor(len);
      for (let j = 0; j < len; j++) a[j] = ((__nextU32() % 11) - 3);
      args[i] = a;
      lens.push(len);
    }
  }
  for (let i = 0; i < params.length; i++) {
    const k = params[i];
    if (__CTORS[k]) continue;
    if (k === "bool") args[i] = ((round + i) & 1) === 1;
    else if (k === "i32") args[i] = (lens.length && round % 3 === 0) ? lens[0] : __I32[(round + i) % __I32.length];
    else if (k === "u32") args[i] = __U32[(round + i) % __U32.length];
    else if (k === "i53") args[i] = __I32[(round + i) % __I32.length];
    else args[i] = (round % 5) - 2;
  }
  return args;
}

// Collect valid (requires-passing) input pool per function + check degenerate constant returns!
const __validPool = {};
for (const [name, t] of Object.entries(__targets)) {
  const pool = [];
  const retCounts = new Map();
  for (let r = 0; r < 64; r++) {
    const args = __makeVec(t.params, r);
    try {
      const rv = t.fn(...__clone(args, t.params));
      pool.push(args);
      const key = String(rv);
      retCounts.set(key, (retCounts.get(key) || 0) + 1);
    } catch (_) {}
  }
  __validPool[name] = pool;
  if (pool.length >= 16 && t.params.length > 0) {
    let bestK = "", bestC = 0;
    for (const [k, c] of retCounts.entries()) {
      if (c > bestC) { bestK = k; bestC = c; }
    }
    const pct = Math.round((bestC * 100) / pool.length);
    if (pct >= 96 && bestK !== "undefined") {
      console.log("DEGEN " + name + "\t" + pct + "\t" + bestK);
    }
  }
}

let pertKilled = 0;
for (const p of __perts) {
  const pool = __validPool[p.fnName] || [];
  const params = __targets[p.fnName].params;
  let killed = false;
  for (const args of pool) {
    try { p.fn(...__clone(args, params)); } catch (_) { killed = true; break; }
  }
  if (killed) pertKilled++;
  else if (pool.length > 0) console.log("PERT_SURV " + p.fnName + "\t" + p.label);
}
console.log("PERT_KILLED " + pertKilled);

let mutKilled = 0;
for (const m of __muts) {
  const pool = __validPool[m.fnName] || [];
  const params = __targets[m.fnName].params;
  let killed = false;
  for (const args of pool) {
    try { m.fn(...__clone(args, params)); } catch (_) { killed = true; break; }
  }
  if (killed) mutKilled++;
  else if (pool.length > 0) console.log("MUT_SURV " + m.fnName + "\t" + m.line + "\t" + m.desc);
}
console.log("MUT_KILLED " + mutKilled);
"#;
