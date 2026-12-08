//! Zero-Alloc Compiled State Machines (`function*` / Sans-I/O) frontend analysis,
//! validation (`IBX1170`–`IBX1174`, `IBX2014`), flat `Step` struct synthesis, and
//! deterministic byte-backed frame layout (`LLP 0020.022`).
//!
//! @ref LLP 0020.022#2-surface-syntax--flat-abi-lowering-post-panel-settled-design
//! @ref LLP 0020.022#3-verified-cross-yield-soundness--continuation-lowering

use oxc_ast::ast::*;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::check::{Checker, FnSig};
use crate::check_gen_sm_frame::{
    collect_expr_mutated_idents, collect_expr_root_idents, collect_stmt_root_idents,
    expr_creates_non_spill_handle, infer_simple_scalar_ty,
};
use crate::check_view_bundle::LogicalParam;
use crate::ir::*;
use crate::types::*;

/// Maximum byte-backed generator frame size (`LLP 0020.022 §2.1.2`, `IBX1172`).
pub(crate) const MAX_GEN_FRAME_BYTES: u32 = 4096;

/// One flattened scalar leaf inside a `Y` or `R` payload or a spilled local variable.
#[derive(Clone, Debug)]
pub(crate) struct ScalarLeaf {
    pub field_name: String,
    pub ty: Ty,
    pub struct_field_idx: Option<usize>,
    pub frame_offset: u32,
}

/// One spilled variable (scalar or flat POD `Value<T>` struct) stored in the byte-backed frame.
#[derive(Clone, Debug)]
pub(crate) struct SpilledVar {
    pub name: String,
    pub sym: SymId,
    pub ty: Ty,
    pub is_const: bool,
    pub brand: Option<SymId>,
    pub range: Option<(i128, i128)>,
    pub leaves: Vec<ScalarLeaf>,
}

/// Active counted-for loop guard info attached to a spilled induction variable.
#[derive(Clone, Debug)]
pub(crate) struct LoopIvGuard<'a> {
    pub iv_sym: SymId,
    pub init_ast: &'a Expression<'a>,
    pub limit_ast: &'a Expression<'a>,
    pub inclusive: bool,
    pub step: i32,
}

/// One scalar / flat-POD parameter passed only to `<name>_start`.
pub(crate) type GenScalarParam = (String, SymId, Ty, Option<SymId>, Option<(i128, i128)>, u32);
type GenLocalDeclInfo = (String, SymId, u32, Option<Ty>, bool, bool, u32);

/// Prepared lowering plan for one `function*` generator (`LLP 0020.022`).
pub(crate) struct PendingGenSm<'a> {
    pub func: &'a oxc_ast::ast::Function<'a>,
    pub name: String,
    pub exported: bool,
    pub decl_span: u32,
    pub yield_ty: Ty,
    pub ret_ty: Ty,
    pub next_ty: Ty,
    pub step_sid: StructId,
    pub y_leaves: Vec<ScalarLeaf>,
    pub r_leaves: Vec<ScalarLeaf>,
    pub frame_bytes: u32,
    pub layout_hash: u32,
    pub spilled: Vec<SpilledVar>,
    /// Scalar / flat-POD params passed only to `foo_start` (and spilled if live across yields).
    pub scalar_params: Vec<GenScalarParam>,
    /// Original logical parameter order: `(param_name, is_env)`.
    pub orig_param_order: Vec<(String, bool)>,
    /// Ordered unique yield site byte spans -> 1-based state ID (`1..=K`).
    pub yield_spans: Vec<u32>,
    pub start_fn_id: FnId,
    pub next_fn_id: FnId,
    pub state_fn_ids: Vec<FnId>,
    pub cert_req: CertReq,
    /// Leading `requires(...)` AST expressions that reference ONLY `env` buffers.
    pub env_requires: Vec<&'a Expression<'a>>,
    /// Leading `requires(...)` AST expressions that reference scalar params (emitted as
    /// contracts in `foo_start` and non-trapping resume guards in `foo__state_k` when immutable).
    pub scalar_requires: Vec<&'a Expression<'a>>,
    /// Identifiers mutated anywhere in the generator body (assignments, updates, `x = yield ...`).
    pub mutated_idents: HashSet<String>,
    pub body_start_idx: usize,
    pub has_errors: bool,
}

/// Return byte width in little-endian frame encoding for a scalar type.
pub(crate) fn scalar_frame_bytes(ty: Ty) -> u32 {
    match ty {
        Ty::Bool => 1,
        Ty::I32 | Ty::U32 => 4,
        Ty::I53 | Ty::I64 | Ty::U64 | Ty::F64 => 8,
        _ => 4,
    }
}

/// Expand a scalar or flat POD `Value<T>` struct into its constituent scalar leaves.
pub(crate) fn flatten_scalar_leaves(
    ty: Ty,
    prefix: &str,
    types: &TypeArena,
    cursor: &mut u32,
) -> Vec<ScalarLeaf> {
    match ty {
        Ty::Void | Ty::Error => Vec::new(),
        Ty::Struct(sid) => {
            let s = types.struct_def(sid);
            let mut out = Vec::with_capacity(s.fields.len());
            for (fi, fld) in s.fields.iter().enumerate() {
                let off = *cursor;
                *cursor += scalar_frame_bytes(fld.ty);
                out.push(ScalarLeaf {
                    field_name: format!("{prefix}{}", fld.name),
                    ty: fld.ty,
                    struct_field_idx: Some(fi),
                    frame_offset: off,
                });
            }
            out
        }
        other => {
            let off = *cursor;
            *cursor += scalar_frame_bytes(other);
            vec![ScalarLeaf {
                field_name: format!("{prefix}val"),
                ty: other,
                struct_field_idx: None,
                frame_offset: off,
            }]
        }
    }
}

fn is_valid_gen_payload_ty(ty: Ty, types: &TypeArena) -> bool {
    matches!(ty, Ty::Void | Ty::Error) || ty.is_scalar() || ty.is_flat_pod_struct(types)
}

fn ty_tag_byte(ty: Ty) -> u8 {
    match ty {
        Ty::Void => 0,
        Ty::Bool => 1,
        Ty::I32 => 2,
        Ty::U32 => 3,
        Ty::I53 => 4,
        Ty::I64 => 5,
        Ty::U64 => 6,
        Ty::F64 => 7,
        _ => 9,
    }
}

fn compute_gen_layout_hash(
    name: &str,
    yield_count: usize,
    frame_bytes: u32,
    r_leaves: &[ScalarLeaf],
    spilled: &[SpilledVar],
) -> u32 {
    let mut h: u32 = 2_166_136_261;
    let mut mix = |bytes: &[u8]| {
        for &b in bytes {
            h ^= b as u32;
            h = h.wrapping_mul(16_777_619);
        }
    };
    mix(b"ibx-gen-sm-v1:");
    mix(name.as_bytes());
    mix(&(yield_count as u32).to_le_bytes());
    mix(&frame_bytes.to_le_bytes());
    for l in r_leaves {
        mix(l.field_name.as_bytes());
        mix(&[ty_tag_byte(l.ty)]);
        mix(&l.frame_offset.to_le_bytes());
    }
    for sv in spilled {
        mix(sv.name.as_bytes());
        for l in &sv.leaves {
            mix(&[ty_tag_byte(l.ty)]);
            mix(&l.frame_offset.to_le_bytes());
        }
    }
    if h == 0 { 0xA5A5_5A5Au32 } else { h }
}

impl Checker {
    /// Pass 3 preparation for a `function*` zero-alloc state machine (`LLP 0020.022`).
    pub(crate) fn prepare_gen_sm<'a>(
        &mut self,
        f: &'a oxc_ast::ast::Function<'a>,
        exported: bool,
        decl_span: u32,
    ) -> Option<PendingGenSm<'a>> {
        let Some(id) = &f.id else {
            self.diags.error(
                "IBX1005",
                f.span.start,
                "Anonymous `function*` generators are forbidden in `.ibx.ts`",
                "Every compiled state machine requires a static symbol name.",
                "Give the generator function an explicit name.",
            );
            return None;
        };
        let name = id.name.to_string();
        if crate::check_v010::is_reserved_intrinsic_name(&name) {
            self.diags.error(
                "IBX1006",
                f.span.start,
                format!("Generator `{name}` shadows a reserved Ibex TS built-in intrinsic"),
                "Built-in intrinsics cannot be redefined.",
                format!("Rename `{name}` to a non-reserved identifier."),
            );
            return None;
        }
        let mut has_errors = false;

        // 1. Parse `Generator<Y, R, N>` return type annotation.
        let (yield_ty, ret_ty, next_ty) = match self.parse_generator_ret_type(f, &name) {
            Some(t) => t,
            None => {
                has_errors = true;
                (Ty::I32, Ty::Void, Ty::Void)
            }
        };
        for (role, ty) in [("yield type `Y`", yield_ty), ("return type `R`", ret_ty), ("resume input type `N`", next_ty)] {
            if !is_valid_gen_payload_ty(ty, &self.types) {
                self.diags.error(
                    "IBX1171",
                    f.span.start,
                    format!(
                        "Generator `{name}` {role} `{}` must be `void`, a scalar, or a flat scalar-only `Value<T>` struct",
                        ty.display(&self.types)
                    ),
                    "Zero-alloc state machines use flat POD step structs compatible with C11/Rust/Wasm/SEAM (`LLP 0020.022 §2.1`).",
                    "Use a scalar (`i32`, `boolean`, `f64`, ...) or a flat `Value<{ ... }>` struct.",
                );
                has_errors = true;
            }
        }

        // 2. Synthesize flat POD `<name>_Step` struct (`is_flat_pod_struct == true`).
        let mut dummy_cur = 0u32;
        let y_leaves_meta = flatten_scalar_leaves(yield_ty, "y_", &self.types, &mut dummy_cur);
        let mut r_cursor = 8u32; // bytes 0..4 layout_hash, 4..8 __pc
        let r_leaves = flatten_scalar_leaves(ret_ty, "r_", &self.types, &mut r_cursor);

        let step_name = format!("{name}_Step");
        let step_sym = self.interner.intern(&step_name);
        let mut step_fields = Vec::with_capacity(1 + y_leaves_meta.len() + r_leaves.len());
        step_fields.push(FieldDef {
            name: "status".to_owned(),
            sym: self.interner.intern("status"),
            ty: Ty::I32,
            range: None,
            brand: None,
            c_offset: 0,
            slab_offset: 0,
        });
        for yl in &y_leaves_meta {
            step_fields.push(FieldDef {
                name: yl.field_name.clone(),
                sym: self.interner.intern(&yl.field_name),
                ty: yl.ty,
                range: None,
                brand: None,
                c_offset: 0,
                slab_offset: 0,
            });
        }
        for rl in &r_leaves {
            step_fields.push(FieldDef {
                name: rl.field_name.clone(),
                sym: self.interner.intern(&rl.field_name),
                ty: rl.ty,
                range: None,
                brand: None,
                c_offset: 0,
                slab_offset: 0,
            });
        }
        let step_sid = self.types.add_struct(StructDef {
            id: StructId(0),
            name: step_name,
            sym: step_sym,
            fields: step_fields,
            kind_tag: None,
            kind_str_tag: None,
            c_size: 0,
            c_align: 1,
            slab_stride: None,
            is_internal_only: false,
            is_skolem: false,
            span_start: decl_span,
        });
        let _ = self.types.solve_layouts();

        // 3. Separate `env` (ViewBundle / buffer) params from `scalar` (scalar / flat POD) params.
        let mut env_flat_params: Vec<(String, SymId, Ty, ParamMode, u32)> = Vec::new();
        let mut env_logical_params: Vec<LogicalParam> = Vec::new();
        let mut env_bundle_params: Vec<BundleParamMeta> = Vec::new();
        let mut env_param_names_set: HashSet<String> = HashSet::default();
        let mut scalar_params: Vec<GenScalarParam> = Vec::new();
        let mut orig_param_order: Vec<(String, bool)> = Vec::new();

        for p in &f.params.items {
            let BindingPattern::BindingIdentifier(pid) = &p.pattern else {
                self.diags.error(
                    "IBX1005",
                    p.span.start,
                    format!("Destructured parameter not supported in generator `{name}`"),
                    "Use plain named parameters.",
                    "Name each parameter explicitly.",
                );
                has_errors = true;
                continue;
            };
            let pname = pid.name.to_string();
            let psym = self.interner.intern(&pname);
            let Some(ann) = &p.type_annotation else {
                self.diags.error(
                    "IBX1002",
                    p.span.start,
                    format!("Parameter `{pname}` of generator `{name}` requires a type annotation"),
                    "Every parameter must have an explicit Ibex TS type.",
                    format!("Annotate `{pname}: i32` or a `ViewBundle` / buffer type."),
                );
                has_errors = true;
                continue;
            };
            let mut dummy_brands = Vec::new();
            let mut dummy_ranges = Vec::new();
            let env_logical_idx = env_logical_params.len();
            if self.try_expand_bundle_param_in_sig(
                &pname,
                p.span.start,
                &ann.type_annotation,
                env_logical_idx,
                &mut env_flat_params,
                &mut dummy_brands,
                &mut dummy_ranges,
                &mut env_logical_params,
                &mut env_bundle_params,
            ) {
                env_param_names_set.insert(pname.clone());
                orig_param_order.push((pname, true));
                continue;
            }
            let pty = self.resolve_type(&ann.type_annotation);
            let pmode = self.resolve_param_mode(&ann.type_annotation, pty);
            let pbrand = self.extract_type_brand(&ann.type_annotation);
            let prange = self.extract_type_range(&ann.type_annotation);
            if pty.is_buffer() {
                let flat_idx = env_flat_params.len();
                env_flat_params.push((pname.clone(), psym, pty, pmode, p.span.start));
                env_logical_params.push(LogicalParam::Single(flat_idx));
                env_param_names_set.insert(pname.clone());
                orig_param_order.push((pname, true));
            } else if pty.is_scalar() || pty.is_flat_pod_struct(&self.types) {
                scalar_params.push((pname.clone(), psym, pty, pbrand, prange, p.span.start));
                orig_param_order.push((pname, false));
            } else {
                self.diags.error(
                    "IBX1171",
                    p.span.start,
                    format!(
                        "Unsupported parameter type `{}` for `{pname}` in generator `{name}`",
                        pty.display(&self.types)
                    ),
                    "Generator parameters must be buffers/`ViewBundle`s (re-borrowed per step) or scalars/flat POD `Value<T>` structs (`LLP 0020.022 §2.1`).",
                    "Use a `ViewBundle`, buffer, scalar, or flat `Value<T>` struct.",
                );
                has_errors = true;
            }
        }

        // 4. Parse leading `certify(...)` & `requires(...)` clauses from `f.body`.
        let mut cert_req = self.req_for_span(decl_span);
        let mut env_requires: Vec<&'a Expression<'a>> = Vec::new();
        let mut scalar_requires: Vec<&'a Expression<'a>> = Vec::new();
        let mut body_start_idx = 0usize;
        let body_stmts: &'a [Statement<'a>] = f
            .body
            .as_ref()
            .map(|b| b.statements.as_slice())
            .unwrap_or(&[]);
        for stmt in body_stmts {
            if let Statement::ExpressionStatement(es) = stmt
                && let Expression::CallExpression(c) = &es.expression
                && let Expression::Identifier(cid) = &c.callee
            {
                if cid.name == "certify" {
                    for arg in &c.arguments {
                        if let Some(Expression::StringLiteral(sl)) = arg.as_expression()
                            && let Some(s) = sl.value.as_str()
                        {
                            self.apply_certify_facet_str(s, sl.span.start, &mut cert_req);
                        }
                    }
                    body_start_idx += 1;
                    continue;
                }
                if cid.name == "ensures" {
                    self.diags.error(
                        "IBX1171",
                        c.span.start,
                        format!("`ensures(...)` is not yet supported directly on `function*` generator `{name}`"),
                        "Generators lower to `<name>_start`/`<name>_next` returning `<name>_Step` structs (`LLP 0020.022 §3`).",
                        "Remove `ensures(...)` from the generator header and verify step outputs at call sites.",
                    );
                    has_errors = true;
                    body_start_idx += 1;
                    continue;
                }
                if cid.name == "requires" {
                    if let Some(cond) = c.arguments.first().and_then(|a| a.as_expression()) {
                        let mut parts = Vec::new();
                        split_logical_and(cond, &mut parts);
                        for part in parts {
                            let mut idents = HashSet::default();
                            collect_expr_root_idents(part, &mut idents);
                            if idents.iter().all(|n| env_param_names_set.contains(n)) {
                                env_requires.push(part);
                            } else {
                                scalar_requires.push(part);
                            }
                        }
                    }
                    body_start_idx += 1;
                    continue;
                }
            }
            break;
        }

        // 5. Validate AST rules (`IBX1170`–`IBX1174`, `IBX2014`) & discover unique `yield` sites + spilled locals.
        let mut yield_spans: Vec<u32> = Vec::new();
        let mut local_decls: Vec<GenLocalDeclInfo> = Vec::new();
        let mut ref_max_epoch: HashMap<String, u32> = HashMap::default();
        let mut mutated_idents: HashSet<String> = HashSet::default();
        let mut yield_epoch: u32 = 0;
        let mut root_scope: HashSet<String> = orig_param_order.iter().map(|(n, _)| n.clone()).collect();
        root_scope.extend(env_param_names_set.iter().cloned());
        let mut scope_stack: Vec<HashSet<String>> = vec![root_scope];

        let exec_stmts = &body_stmts[body_start_idx..];
        let mut val_ctx = GenValCtx {
            name: &name,
            cert_req,
            yield_spans: &mut yield_spans,
            local_decls: &mut local_decls,
            ref_max_epoch: &mut ref_max_epoch,
            mutated_idents: &mut mutated_idents,
            scope_stack: &mut scope_stack,
            has_any_yield: exec_stmts.iter().any(stmt_contains_yield),
            env_param_names: &env_param_names_set,
            has_errors: &mut has_errors,
            next_ty,
        };
        let mut before_yield = false;
        self.validate_gen_stmts(exec_stmts, &mut yield_epoch, &mut before_yield, &mut val_ctx);

        // Enforce `IBX1170`: non-parameter local buffer/subview/arena/bundle live across `yield`.
        // Compare each declaration's `decl_epoch` against the maximum `yield_epoch` where it is referenced,
        // so handles created *after* a `yield` and used only within that same step are allowed!
        for (lname, _, lspan, _, _, is_non_spill_handle, decl_epoch) in &local_decls {
            if *is_non_spill_handle
                && ref_max_epoch.get(lname).copied().unwrap_or(0) > *decl_epoch
            {
                self.diags.error(
                    "IBX1170",
                    *lspan,
                    format!("Buffer/view/arena binding `{lname}` cannot stay live across `yield` in `{name}`"),
                    "Derived subviews, `BumpArena` handles, and local `ViewBundle` bindings are scoped to one step (`LLP 0020.022 §2.1.3`).",
                    "Re-derive the view or open a fresh arena from re-borrowed `env` parameters after `yield`.",
                );
                has_errors = true;
            }
        }

        // 6. Assign deterministic byte-backed frame layout (`<= 4096` bytes, `IBX1172`).
        let mut frame_cursor = r_cursor;
        let mut spilled: Vec<SpilledVar> = Vec::new();
        let mut seen_spill_syms: HashMap<SymId, Ty> = HashMap::default();

        for (pname, psym, pty, pbrand, prange, _) in &scalar_params {
            if seen_spill_syms.insert(*psym, *pty).is_none() {
                let leaves = flatten_scalar_leaves(*pty, &format!("s_{pname}_"), &self.types, &mut frame_cursor);
                spilled.push(SpilledVar {
                    name: pname.clone(),
                    sym: *psym,
                    ty: *pty,
                    is_const: false,
                    brand: *pbrand,
                    range: *prange,
                    leaves,
                });
            }
        }
        for (lname, lsym, lspan, lty_opt, is_const, is_non_spill, _) in &local_decls {
            if *is_non_spill {
                continue;
            }
            if let Some(lty) = *lty_opt
                && (lty.is_scalar() || lty.is_flat_pod_struct(&self.types))
            {
                if let Some(&prev_ty) = seen_spill_syms.get(lsym) {
                    if prev_ty != lty {
                        self.diags.error(
                            "IBX1171",
                            *lspan,
                            format!(
                                "Generator local `{lname}` is redeclared with conflicting type `{}` (previously `{}`)",
                                lty.display(&self.types),
                                prev_ty.display(&self.types)
                            ),
                            "Spilled generator locals share a static frame slot per name (`LLP 0020.022 §2.1.2`).",
                            format!("Use a distinct variable name for `{lname}`."),
                        );
                        has_errors = true;
                    }
                    continue;
                }
                seen_spill_syms.insert(*lsym, lty);
                let leaves = flatten_scalar_leaves(lty, &format!("s_{lname}_"), &self.types, &mut frame_cursor);
                spilled.push(SpilledVar {
                    name: lname.clone(),
                    sym: *lsym,
                    ty: lty,
                    is_const: *is_const,
                    brand: None,
                    range: None,
                    leaves,
                });
            }
        }

        if frame_cursor > MAX_GEN_FRAME_BYTES {
            self.diags.error(
                "IBX1172",
                decl_span,
                format!("Generator `{name}` frame requires {frame_cursor} bytes, exceeding the {MAX_GEN_FRAME_BYTES}-byte limit"),
                "Zero-alloc generator frames are caller-owned fixed byte slices capped at 4 KiB (`LLP 0020.022 §2.1.2`).",
                "Store large working state in a caller-owned `ViewBundle` buffer instead of cross-yield locals.",
            );
            has_errors = true;
        }
        let layout_hash = compute_gen_layout_hash(
            &name,
            yield_spans.len(),
            frame_cursor,
            &r_leaves,
            &spilled,
        );

        // 7. Register `<name>_FRAME_BYTES` constant global + `FnSig`s for `_start`, `_next`, and `__state_1..K`.
        let fb_name = format!("{name}_FRAME_BYTES");
        let fb_sym = self.interner.intern(&fb_name);
        let fb_gid = GlobalId(self.globals.len() as u32);
        self.globals.push(GlobalDecl {
            id: fb_gid,
            name: fb_name,
            sym: fb_sym,
            ty: Ty::I32,
            is_const: true,
            exported,
            is_readonly: true,
            range: Some((frame_cursor as i128, frame_cursor as i128)),
            brand: None,
            init: Expr::unbranded(Ty::I32, decl_span, ExprKind::LitI32(frame_cursor as i32)),
            span: decl_span,
        });
        self.global_by_sym.insert(fb_sym, fb_gid);
        self.const_i32_globals.insert(fb_sym, frame_cursor as i32);

        let step_ty = Ty::Struct(step_sid);
        let fresh_gen_param = |base: &str| -> String {
            if !orig_param_order.iter().any(|(n, _)| n == base) {
                return base.to_owned();
            }
            let mut k = 0u32;
            loop {
                let cand = if k == 0 {
                    format!("gen_{base}")
                } else {
                    format!("gen_{base}_{k}")
                };
                if !orig_param_order.iter().any(|(n, _)| n == &cand) {
                    return cand;
                }
                k += 1;
            }
        };
        let frame_param_name = fresh_gen_param("frame");
        let input_param_name = fresh_gen_param("input");
        let frame_sym = self.interner.intern("__ibx_frame");
        let input_sym = self.interner.intern("__ibx_input");
        let has_input = !matches!(next_ty, Ty::Void | Ty::Error);

        // Helper to build `(frame, [input], ...env, [...scalars])` FnSig with shifted bundle indices.
        let mut register_sig = |fn_name: String, is_exported: bool, with_input: bool, with_scalars: bool| -> FnId {
            let fn_id = FnId(self.fn_sigs.len() as u32);
            let sym = self.interner.intern(&fn_name);
            let mut params = Vec::new();
            let mut param_brands = Vec::new();
            let mut param_ranges = Vec::new();
            let mut logical_params = Vec::new();
            let mut bundle_params = Vec::new();

            // Param 0: `frame: InOut<Uint8Array>`
            params.push((
                frame_param_name.to_owned(),
                frame_sym,
                Ty::TypedArray(TaKind::U8),
                ParamMode::InOut,
                decl_span,
            ));
            param_brands.push(None);
            param_ranges.push(None);
            logical_params.push(LogicalParam::Single(0));

            if with_input {
                let idx = params.len();
                params.push((
                    input_param_name.to_owned(),
                    input_sym,
                    next_ty,
                    ParamMode::In,
                    decl_span,
                ));
                param_brands.push(None);
                param_ranges.push(None);
                logical_params.push(LogicalParam::Single(idx));
            }

            let flat_shift = params.len();
            let logical_shift = logical_params.len();
            for ep in &env_flat_params {
                params.push(ep.clone());
                param_brands.push(None);
                param_ranges.push(None);
            }
            for lp in &env_logical_params {
                match lp {
                    LogicalParam::Single(i) => logical_params.push(LogicalParam::Single(i + flat_shift)),
                    LogicalParam::Bundle {
                        name: bname,
                        bundle_sym,
                        flat_start,
                        flat_len,
                    } => {
                        logical_params.push(LogicalParam::Bundle {
                            name: bname.clone(),
                            bundle_sym: *bundle_sym,
                            flat_start: flat_start + flat_shift,
                            flat_len: *flat_len,
                        });
                    }
                }
            }
            for bp in &env_bundle_params {
                let mut shifted = bp.clone();
                shifted.logical_param_idx += logical_shift;
                shifted.flat_start += flat_shift;
                for fld in &mut shifted.fields {
                    fld.flat_param_idx += flat_shift;
                }
                bundle_params.push(shifted);
            }

            if with_scalars {
                for (sname, ssym, sty, sbrand, srange, sspan) in &scalar_params {
                    let idx = params.len();
                    params.push((sname.clone(), *ssym, *sty, ParamMode::In, *sspan));
                    param_brands.push(*sbrand);
                    param_ranges.push(*srange);
                    logical_params.push(LogicalParam::Single(idx));
                }
            }

            self.fn_by_sym.insert(sym, fn_id);
            self.fn_sigs.push(FnSig {
                id: fn_id,
                name: fn_name,
                sym,
                exported: is_exported,
                params,
                param_brands,
                param_ranges,
                logical_params,
                bundle_params,
                ret_ty: step_ty,
                ret_range: None,
                ret_brand: None,
                req: cert_req,
                span: decl_span,
            });
            fn_id
        };

        let mut state_fn_ids = Vec::with_capacity(yield_spans.len());
        for k in 1..=yield_spans.len() {
            state_fn_ids.push(register_sig(format!("{name}__state_{k}"), false, has_input, false));
        }
        let start_fn_id = register_sig(format!("{name}_start"), exported, false, true);
        let next_fn_id = register_sig(format!("{name}_next"), exported, has_input, false);

        Some(PendingGenSm {
            func: f,
            name,
            exported,
            decl_span,
            yield_ty,
            ret_ty,
            next_ty,
            step_sid,
            y_leaves: y_leaves_meta,
            r_leaves,
            frame_bytes: frame_cursor,
            layout_hash,
            spilled,
            scalar_params,
            orig_param_order,
            yield_spans,
            start_fn_id,
            next_fn_id,
            state_fn_ids,
            cert_req,
            env_requires,
            scalar_requires,
            mutated_idents,
            body_start_idx,
            has_errors,
        })
    }

    fn parse_generator_ret_type(
        &mut self,
        f: &oxc_ast::ast::Function<'_>,
        name: &str,
    ) -> Option<(Ty, Ty, Ty)> {
        let Some(rt) = &f.return_type else {
            self.diags.error(
                "IBX1002",
                f.span.start,
                format!("Generator `{name}` requires an explicit `Generator<Y, R, N>` return type"),
                "Zero-alloc state machines synthesize flat `Step` structs from `Generator<Y, R, N>` (`LLP 0020.022 §2.1`).",
                format!("Annotate `export function* {name}(...): Generator<YieldTy, RetTy, NextTy>`."),
            );
            return None;
        };
        let TSType::TSTypeReference(tr) = &rt.type_annotation else {
            self.diags.error(
                "IBX1171",
                rt.span.start,
                format!("Generator `{name}` return type must be `Generator<Y, R, N>`"),
                "Specify yielded effect `Y`, return `R`, and resume input `N` via `Generator<Y, R, N>`.",
                "Annotate `: Generator<IoEffect, i32, IoReply>`.",
            );
            return None;
        };
        let TSTypeName::IdentifierReference(id) = &tr.type_name else {
            self.diags.error(
                "IBX1171",
                rt.span.start,
                format!("Generator `{name}` return type must be `Generator<Y, R, N>`"),
                "Qualified type names are not supported for generator return types.",
                "Annotate `: Generator<YieldTy, RetTy, NextTy>`.",
            );
            return None;
        };
        if id.name != "Generator" {
            self.diags.error(
                "IBX1171",
                rt.span.start,
                format!("Generator `{name}` return type must be `Generator<Y, R, N>`, found `{}`", id.name),
                "Compiled state machines use TypeScript's standard `Generator<Y, R, N>` return annotation.",
                "Replace the return type with `Generator<Y, R, N>`.",
            );
            return None;
        }
        let args = tr.type_arguments.as_ref().map(|ta| ta.params.as_slice()).unwrap_or(&[]);
        if args.is_empty() || args.len() > 3 {
            self.diags.error(
                "IBX1171",
                rt.span.start,
                format!("`Generator<Y, R, N>` on `{name}` expects 1 to 3 type arguments"),
                "Provide `Generator<Y>`, `Generator<Y, R>`, or `Generator<Y, R, N>`.",
                "Annotate `: Generator<YieldTy, RetTy, NextTy>`.",
            );
            return None;
        }
        let y_ty = self.resolve_type(&args[0]);
        let r_ty = args.get(1).map_or(Ty::Void, |t| self.resolve_type(t));
        let n_ty = args.get(2).map_or(Ty::Void, |t| self.resolve_type(t));
        Some((y_ty, r_ty, n_ty))
    }

    fn apply_certify_facet_str(&mut self, facet: &str, span: u32, req: &mut CertReq) {
        match facet {
            "no-alloc" => req.no_alloc = true,
            "bounds-eliminated" => req.bounds_eliminated = true,
            "no-indirect-call" => req.no_indirect_call = true,
            "disjoint-buffers" => req.disjoint_buffers = true,
            "no-vm-boundary" => req.no_vm_boundary = true,
            "no-mutable-global" => req.no_mutable_global = true,
            "total" | "terminates" => req.total = true,
            "step-bounded" => req.step_bounded = true,
            "pure" => req.pure = true,
            "bit-exact" => req.bit_exact = true,
            "trap-atomic" => req.trap_atomic = true,
            "finite" => req.finite = true,
            "no-trap" => req.no_trap = true,
            "recursion-free" => req.recursion_free = true,
            "no-io" => req.no_io = true,
            _ => {
                self.diags.error(
                    "IBX1030",
                    span,
                    format!("Unknown `certify` facet `{facet}` on generator"),
                    "Use standard Ibex TS certification facets including `step-bounded` or `terminates`.",
                    "See `LLP 0020.022 §3.2` for generator certification facets.",
                );
            }
        }
    }

    fn validate_gen_stmts(
        &mut self,
        stmts: &[Statement<'_>],
        yield_epoch: &mut u32,
        in_yielding_loop_before_yield: &mut bool,
        vctx: &mut GenValCtx<'_>,
    ) {
        for s in stmts {
            self.validate_gen_stmt(s, yield_epoch, in_yielding_loop_before_yield, vctx);
        }
    }

    fn record_expr_refs(&self, expr: &Expression<'_>, epoch: u32, vctx: &mut GenValCtx<'_>) {
        let mut idents = HashSet::default();
        collect_expr_root_idents(expr, &mut idents);
        for name in idents {
            vctx.ref_max_epoch
                .entry(name)
                .and_modify(|e| *e = (*e).max(epoch))
                .or_insert(epoch);
        }
        collect_expr_mutated_idents(expr, vctx.mutated_idents);
    }

    fn validate_gen_stmt(
        &mut self,
        stmt: &Statement<'_>,
        yield_epoch: &mut u32,
        in_yielding_loop_before_yield: &mut bool,
        vctx: &mut GenValCtx<'_>,
    ) {
        match stmt {
            Statement::BlockStatement(b) => {
                vctx.scope_stack.push(HashSet::default());
                self.validate_gen_stmts(&b.body, yield_epoch, in_yielding_loop_before_yield, vctx);
                vctx.scope_stack.pop();
            }
            Statement::VariableDeclaration(vd) => {
                let is_const = vd.kind == VariableDeclarationKind::Const;
                if vd.declarations.len() > 1
                    && vd
                        .declarations
                        .iter()
                        .any(|d| d.init.as_ref().is_some_and(expr_contains_yield))
                {
                    self.diags.error(
                        "IBX1171",
                        vd.span.start,
                        format!("Multi-variable declaration with `yield` is not supported in `{}`", vctx.name),
                        "Keep `const x = yield ...;` as a single-variable declaration (`LLP 0020.022 §3.2`).",
                        "Split each declaration onto its own statement.",
                    );
                    *vctx.has_errors = true;
                }
                for d in &vd.declarations {
                    let Some(id) = d.id.get_binding_identifier() else {
                        continue;
                    };
                    let lname = id.name.to_string();
                    let lsym = self.interner.intern(&lname);
                    if vctx.has_any_yield
                        && vctx.scope_stack.iter().any(|sc| sc.contains(&lname))
                    {
                        self.diags.error(
                            "IBX1171",
                            d.span.start,
                            format!("Local `{lname}` shadows an enclosing binding inside yielding generator `{}`", vctx.name),
                            "Zero-alloc generator frames map each spilled variable name to one static frame slot (`LLP 0020.022 §2.1.2`).",
                            format!("Rename the inner `{lname}` variable to a distinct identifier."),
                        );
                        *vctx.has_errors = true;
                    }
                    if let Some(cur_sc) = vctx.scope_stack.last_mut() {
                        cur_sc.insert(lname.clone());
                    }
                    let mut decl_ty = d
                        .type_annotation
                        .as_ref()
                        .map(|a| self.resolve_type(&a.type_annotation));
                    let mut is_non_spill = decl_ty.is_some_and(|t| t.is_buffer());
                    if let Some(ann) = &d.type_annotation
                        && crate::check_view_bundle::named_view_bundle_sym(self, &ann.type_annotation)
                            .is_some()
                    {
                        is_non_spill = true;
                    }
                    if let Some(init) = &d.init {
                        if let Some(y) = unwrap_direct_yield(init) {
                            self.validate_direct_yield(y, yield_epoch, in_yielding_loop_before_yield, vctx);
                            if decl_ty.is_none() {
                                decl_ty = Some(vctx.next_ty);
                            }
                        } else {
                            self.reject_nested_yields_in_expr(init, vctx);
                            self.record_expr_refs(init, *yield_epoch, vctx);
                            if expr_creates_non_spill_handle(init) {
                                is_non_spill = true;
                            }
                            if decl_ty.is_none() {
                                decl_ty = infer_simple_scalar_ty(init);
                            }
                        }
                    }
                    vctx.local_decls
                        .push((lname, lsym, d.span.start, decl_ty, is_const, is_non_spill, *yield_epoch));
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Some(y) = unwrap_direct_yield(&es.expression) {
                    self.validate_direct_yield(y, yield_epoch, in_yielding_loop_before_yield, vctx);
                    return;
                }
                if let Expression::AssignmentExpression(ae) = &es.expression
                    && ae.operator == AssignmentOperator::Assign
                    && matches!(ae.left, AssignmentTarget::AssignmentTargetIdentifier(_))
                    && let Some(y) = unwrap_direct_yield(&ae.right)
                {
                    if let AssignmentTarget::AssignmentTargetIdentifier(id) = &ae.left {
                        vctx.mutated_idents.insert(id.name.to_string());
                        vctx.ref_max_epoch
                            .entry(id.name.to_string())
                            .and_modify(|e| *e = (*e).max(*yield_epoch))
                            .or_insert(*yield_epoch);
                    }
                    self.validate_direct_yield(y, yield_epoch, in_yielding_loop_before_yield, vctx);
                    return;
                }
                self.reject_nested_yields_in_expr(&es.expression, vctx);
                self.record_expr_refs(&es.expression, *yield_epoch, vctx);
            }
            Statement::IfStatement(ifs) => {
                self.reject_nested_yields_in_expr(&ifs.test, vctx);
                self.record_expr_refs(&ifs.test, *yield_epoch, vctx);
                let mut then_by = *in_yielding_loop_before_yield;
                self.validate_gen_stmt(&ifs.consequent, yield_epoch, &mut then_by, vctx);
                let mut else_by = *in_yielding_loop_before_yield;
                if let Some(alt) = &ifs.alternate {
                    self.validate_gen_stmt(alt, yield_epoch, &mut else_by, vctx);
                }
                *in_yielding_loop_before_yield = then_by || else_by;
            }
            Statement::ForStatement(fs) => {
                let body_has_yield = stmt_contains_yield(&fs.body);
                let pre_epoch = *yield_epoch;
                vctx.scope_stack.push(HashSet::default());
                if let Some(ForStatementInit::VariableDeclaration(vd)) = &fs.init {
                    for d in &vd.declarations {
                        if let Some(id) = d.id.get_binding_identifier() {
                            let iv_name = id.name.to_string();
                            if vctx.has_any_yield
                                && vctx.scope_stack.iter().any(|sc| sc.contains(&iv_name))
                            {
                                self.diags.error(
                                    "IBX1171",
                                    d.span.start,
                                    format!("Loop variable `{iv_name}` shadows an enclosing binding inside yielding generator `{}`", vctx.name),
                                    "Zero-alloc generator frames map each spilled variable name to one static frame slot (`LLP 0020.022 §2.1.2`).",
                                    format!("Rename loop variable `{iv_name}` to a distinct identifier."),
                                );
                                *vctx.has_errors = true;
                            }
                            if let Some(cur_sc) = vctx.scope_stack.last_mut() {
                                cur_sc.insert(iv_name.clone());
                            }
                            let decl_ty = d
                                .type_annotation
                                .as_ref()
                                .map(|a| self.resolve_type(&a.type_annotation))
                                .or(Some(Ty::I32));
                            vctx.local_decls.push((
                                iv_name,
                                self.interner.intern(id.name.as_str()),
                                d.span.start,
                                decl_ty,
                                false,
                                false,
                                pre_epoch,
                            ));
                        }
                        if let Some(init) = &d.init {
                            self.reject_nested_yields_in_expr(init, vctx);
                            self.record_expr_refs(init, pre_epoch, vctx);
                        }
                    }
                }
                if let Some(test) = &fs.test {
                    self.reject_nested_yields_in_expr(test, vctx);
                    self.record_expr_refs(test, pre_epoch, vctx);
                }
                if let Some(upd) = &fs.update {
                    self.reject_nested_yields_in_expr(upd, vctx);
                    self.record_expr_refs(upd, pre_epoch, vctx);
                }
                if body_has_yield {
                    if stmt_can_bypass_yield_to_loop_backedge(&fs.body) {
                        self.diags.error(
                            "IBX1174",
                            fs.span.start,
                            format!("Yielding `for` loop in `{}` has a path back to the loop header that bypasses `yield`", vctx.name),
                            "Zero-alloc state machines require every yielding loop iteration to suspend or exit so each step is acyclic (`LLP 0020.022 §3.2`).",
                            "Move non-yielding scanning into a nested yield-free counted loop before `yield`, and remove yield-bypassing `continue` paths.",
                        );
                        *vctx.has_errors = true;
                    }
                    let mut inner_by = true;
                    self.validate_gen_stmt(&fs.body, yield_epoch, &mut inner_by, vctx);
                    let post_epoch = (*yield_epoch).max(pre_epoch + 1);
                    let mut body_refs = HashSet::default();
                    collect_stmt_root_idents(&fs.body, &mut body_refs);
                    if let Some(test) = &fs.test {
                        collect_expr_root_idents(test, &mut body_refs);
                    }
                    if let Some(upd) = &fs.update {
                        collect_expr_root_idents(upd, &mut body_refs);
                    }
                    for r in body_refs {
                        // Only handles declared BEFORE the loop re-enter across the backedge!
                        if vctx.local_decls.iter().any(|d| d.0 == r && d.6 <= pre_epoch) {
                            vctx.ref_max_epoch
                                .entry(r)
                                .and_modify(|e| *e = (*e).max(post_epoch))
                                .or_insert(post_epoch);
                        }
                    }
                    *yield_epoch = post_epoch;
                    *in_yielding_loop_before_yield = false;
                } else {
                    let mut inner_by = false;
                    self.validate_gen_stmt(&fs.body, yield_epoch, &mut inner_by, vctx);
                }
                vctx.scope_stack.pop();
            }
            Statement::WhileStatement(ws) => {
                let body_has_yield = stmt_contains_yield(&ws.body);
                let pre_epoch = *yield_epoch;
                self.reject_nested_yields_in_expr(&ws.test, vctx);
                self.record_expr_refs(&ws.test, pre_epoch, vctx);
                if body_has_yield {
                    if vctx.cert_req.total {
                        self.diags.error(
                            "IBX2014",
                            ws.span.start,
                            format!("Yielding `while` loop in `{}` cannot certify `terminates`", vctx.name),
                            "`certify(\"terminates\")` requires statically verified total workflow termination across yields (`LLP 0020.022 §3.2`).",
                            "Use `certify(\"step-bounded\")` for unbounded event/protocol loops, or rewrite as a bounded counted `for` loop.",
                        );
                        *vctx.has_errors = true;
                    }
                    if stmt_can_bypass_yield_to_loop_backedge(&ws.body) {
                        self.diags.error(
                            "IBX1174",
                            ws.span.start,
                            format!("Yielding `while` loop in `{}` has a path back to the loop header that bypasses `yield`", vctx.name),
                            "Zero-alloc state machines require every yielding loop iteration to suspend or exit so each step is acyclic (`LLP 0020.022 §3.2`).",
                            "Move non-yielding scanning into a nested yield-free counted loop before `yield`.",
                        );
                        *vctx.has_errors = true;
                    }
                    let mut inner_by = true;
                    self.validate_gen_stmt(&ws.body, yield_epoch, &mut inner_by, vctx);
                    let post_epoch = (*yield_epoch).max(pre_epoch + 1);
                    let mut body_refs = HashSet::default();
                    collect_stmt_root_idents(&ws.body, &mut body_refs);
                    collect_expr_root_idents(&ws.test, &mut body_refs);
                    for r in body_refs {
                        if vctx.local_decls.iter().any(|d| d.0 == r && d.6 <= pre_epoch) {
                            vctx.ref_max_epoch
                                .entry(r)
                                .and_modify(|e| *e = (*e).max(post_epoch))
                                .or_insert(post_epoch);
                        }
                    }
                    *yield_epoch = post_epoch;
                    *in_yielding_loop_before_yield = false;
                } else {
                    let mut inner_by = false;
                    self.validate_gen_stmt(&ws.body, yield_epoch, &mut inner_by, vctx);
                }
            }
            Statement::ContinueStatement(c) => {
                if *in_yielding_loop_before_yield {
                    self.diags.error(
                        "IBX1174",
                        c.span.start,
                        format!("Yield-bypassing `continue` inside yielding loop in `{}`", vctx.name),
                        "Jumping back to a yielding loop header without yielding creates a within-step cycle (`LLP 0020.022 §3.2`).",
                        "Move skip/filter logic into an inner yield-free loop before `yield`.",
                    );
                    *vctx.has_errors = true;
                }
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    self.reject_nested_yields_in_expr(arg, vctx);
                    self.record_expr_refs(arg, *yield_epoch, vctx);
                }
            }
            Statement::SwitchStatement(sw) => {
                self.reject_nested_yields_in_expr(&sw.discriminant, vctx);
                self.record_expr_refs(&sw.discriminant, *yield_epoch, vctx);
                if stmt_contains_yield(stmt) {
                    self.diags.error(
                        "IBX1171",
                        sw.span.start,
                        format!("`switch` containing `yield` is not supported in generator `{}`", vctx.name),
                        "Zero-alloc state machines lower `if`/`else`, counted `for`, and `while` across `yield` (`LLP 0020.022 §3.2`).",
                        "Rewrite yielding `switch` branches as an `if`/`else if`/`else` chain.",
                    );
                    *vctx.has_errors = true;
                    return;
                }
                let mut any_by = *in_yielding_loop_before_yield;
                for case in &sw.cases {
                    let mut cby = *in_yielding_loop_before_yield;
                    self.validate_gen_stmts(&case.consequent, yield_epoch, &mut cby, vctx);
                    any_by |= cby;
                }
                *in_yielding_loop_before_yield = any_by;
            }
            Statement::TryStatement(ts) if stmt_contains_yield(stmt) => {
                self.diags.error(
                    "IBX1171",
                    ts.span.start,
                    format!("`try`/`finally` cannot span `yield` in generator `{}`", vctx.name),
                    "Zero-alloc state machines do not unwind JS exception frames across yields (`LLP 0020.022 §3.2`).",
                    "Remove `try`/`finally` around `yield`.",
                );
                *vctx.has_errors = true;
            }
            _ => {}
        }
    }

    fn validate_direct_yield(
        &mut self,
        y: &YieldExpression<'_>,
        yield_epoch: &mut u32,
        in_yielding_loop_before_yield: &mut bool,
        vctx: &mut GenValCtx<'_>,
    ) {
        if y.delegate {
            self.diags.error(
                "IBX1173",
                y.span.start,
                format!("Delegating `yield*` is not supported in zero-alloc generator `{}`", vctx.name),
                "Nested generator delegation requires dynamic frame stacks (`LLP 0020.022 §3.2`).",
                "Inline the step or call a synchronous helper function instead of `yield*`.",
            );
            *vctx.has_errors = true;
            return;
        }
        if let Some(arg) = &y.argument {
            self.reject_nested_yields_in_expr(arg, vctx);
            self.record_expr_refs(arg, *yield_epoch, vctx);
        }
        if !vctx.yield_spans.contains(&y.span.start) {
            vctx.yield_spans.push(y.span.start);
        }
        *yield_epoch += 1;
        *in_yielding_loop_before_yield = false;
    }

    fn reject_nested_yields_in_expr(&mut self, expr: &Expression<'_>, vctx: &mut GenValCtx<'_>) {
        match expr {
            Expression::YieldExpression(y) => {
                if y.delegate {
                    self.diags.error(
                        "IBX1173",
                        y.span.start,
                        format!("Delegating `yield*` is not supported in zero-alloc generator `{}`", vctx.name),
                        "Nested generator delegation requires dynamic frame stacks (`LLP 0020.022 §3.2`).",
                        "Inline the step or call a synchronous helper function instead of `yield*`.",
                    );
                } else {
                    self.diags.error(
                        "IBX1171",
                        y.span.start,
                        format!("Nested `yield` inside a sub-expression is forbidden in `{}`", vctx.name),
                        "`yield` must appear at statement level (`yield e;`, `const x = yield e;`, `let x = yield e;`, or `x = yield e;`) (`LLP 0020.022 §3.2`).",
                        "Bind `const tmp = yield ...;` on its own statement first, then use `tmp` in the expression.",
                    );
                }
                *vctx.has_errors = true;
            }
            Expression::ParenthesizedExpression(p) => self.reject_nested_yields_in_expr(&p.expression, vctx),
            Expression::UnaryExpression(u) => self.reject_nested_yields_in_expr(&u.argument, vctx),
            Expression::BinaryExpression(b) => {
                self.reject_nested_yields_in_expr(&b.left, vctx);
                self.reject_nested_yields_in_expr(&b.right, vctx);
            }
            Expression::LogicalExpression(l) => {
                self.reject_nested_yields_in_expr(&l.left, vctx);
                self.reject_nested_yields_in_expr(&l.right, vctx);
            }
            Expression::ConditionalExpression(c) => {
                self.reject_nested_yields_in_expr(&c.test, vctx);
                self.reject_nested_yields_in_expr(&c.consequent, vctx);
                self.reject_nested_yields_in_expr(&c.alternate, vctx);
            }
            Expression::CallExpression(c) => {
                self.reject_nested_yields_in_expr(&c.callee, vctx);
                for a in &c.arguments {
                    if let Some(ae) = a.as_expression() {
                        self.reject_nested_yields_in_expr(ae, vctx);
                    }
                }
            }
            Expression::ObjectExpression(o) => {
                for prop in &o.properties {
                    if let ObjectPropertyKind::ObjectProperty(p) = prop {
                        self.reject_nested_yields_in_expr(&p.value, vctx);
                    }
                }
            }
            Expression::ArrayExpression(a) => {
                for el in &a.elements {
                    if let Some(e) = el.as_expression() {
                        self.reject_nested_yields_in_expr(e, vctx);
                    }
                }
            }
            Expression::StaticMemberExpression(m) => self.reject_nested_yields_in_expr(&m.object, vctx),
            Expression::ComputedMemberExpression(m) => {
                self.reject_nested_yields_in_expr(&m.object, vctx);
                self.reject_nested_yields_in_expr(&m.expression, vctx);
            }
            Expression::AssignmentExpression(a) => self.reject_nested_yields_in_expr(&a.right, vctx),
            Expression::SequenceExpression(s) => {
                for e in &s.expressions {
                    self.reject_nested_yields_in_expr(e, vctx);
                }
            }
            _ => {}
        }
    }
}

struct GenValCtx<'a> {
    name: &'a str,
    cert_req: CertReq,
    yield_spans: &'a mut Vec<u32>,
    local_decls: &'a mut Vec<GenLocalDeclInfo>,
    ref_max_epoch: &'a mut HashMap<String, u32>,
    mutated_idents: &'a mut HashSet<String>,
    scope_stack: &'a mut Vec<HashSet<String>>,
    has_any_yield: bool,
    #[allow(dead_code)]
    env_param_names: &'a HashSet<String>,
    has_errors: &'a mut bool,
    next_ty: Ty,
}

fn split_logical_and<'a>(mut expr: &'a Expression<'a>, out: &mut Vec<&'a Expression<'a>>) {
    while let Expression::ParenthesizedExpression(p) = expr {
        expr = &p.expression;
    }
    if let Expression::LogicalExpression(l) = expr
        && l.operator == LogicalOperator::And
    {
        split_logical_and(&l.left, out);
        split_logical_and(&l.right, out);
    } else {
        out.push(expr);
    }
}

pub(crate) fn unwrap_direct_yield<'a>(mut expr: &'a Expression<'a>) -> Option<&'a YieldExpression<'a>> {
    while let Expression::ParenthesizedExpression(p) = expr {
        expr = &p.expression;
    }
    if let Expression::YieldExpression(y) = expr {
        Some(y)
    } else {
        None
    }
}

pub(crate) fn stmt_contains_yield(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::BlockStatement(b) => b.body.iter().any(stmt_contains_yield),
        Statement::VariableDeclaration(vd) => vd
            .declarations
            .iter()
            .any(|d| d.init.as_ref().is_some_and(expr_contains_yield)),
        Statement::ExpressionStatement(es) => expr_contains_yield(&es.expression),
        Statement::IfStatement(ifs) => {
            expr_contains_yield(&ifs.test)
                || stmt_contains_yield(&ifs.consequent)
                || ifs.alternate.as_ref().is_some_and(|a| stmt_contains_yield(a))
        }
        Statement::ForStatement(fs) => stmt_contains_yield(&fs.body),
        Statement::WhileStatement(ws) => stmt_contains_yield(&ws.body),
        Statement::SwitchStatement(sw) => {
            sw.cases.iter().any(|c| c.consequent.iter().any(stmt_contains_yield))
        }
        Statement::ReturnStatement(r) => r.argument.as_ref().is_some_and(expr_contains_yield),
        Statement::TryStatement(t) => {
            t.block.body.iter().any(stmt_contains_yield)
                || t.handler.as_ref().is_some_and(|h| h.body.body.iter().any(stmt_contains_yield))
                || t.finalizer.as_ref().is_some_and(|f| f.body.iter().any(stmt_contains_yield))
        }
        _ => false,
    }
}

pub(crate) fn expr_contains_yield(expr: &Expression<'_>) -> bool {
    match expr {
        Expression::YieldExpression(_) => true,
        Expression::ParenthesizedExpression(p) => expr_contains_yield(&p.expression),
        Expression::UnaryExpression(u) => expr_contains_yield(&u.argument),
        Expression::BinaryExpression(b) => expr_contains_yield(&b.left) || expr_contains_yield(&b.right),
        Expression::LogicalExpression(l) => expr_contains_yield(&l.left) || expr_contains_yield(&l.right),
        Expression::ConditionalExpression(c) => {
            expr_contains_yield(&c.test)
                || expr_contains_yield(&c.consequent)
                || expr_contains_yield(&c.alternate)
        }
        Expression::CallExpression(c) => {
            expr_contains_yield(&c.callee)
                || c.arguments.iter().any(|a| a.as_expression().is_some_and(expr_contains_yield))
        }
        Expression::AssignmentExpression(a) => expr_contains_yield(&a.right),
        Expression::ObjectExpression(o) => o.properties.iter().any(|p| {
            matches!(p, ObjectPropertyKind::ObjectProperty(op) if expr_contains_yield(&op.value))
        }),
        _ => false,
    }
}

/// Abstract path-flow result for the Acyclic-Step Fence (`IBX1174`):
/// returns `true` if ANY control-flow path from the start of `stmt` can fall through
/// (or hit `continue`) to the enclosing loop's back-edge WITHOUT passing through a `yield`,
/// `return`, or `break`.
fn stmt_can_bypass_yield_to_loop_backedge(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::BlockStatement(b) => stmts_can_bypass_yield(&b.body),
        Statement::VariableDeclaration(vd) => !vd
            .declarations
            .iter()
            .any(|d| d.init.as_ref().is_some_and(|e| unwrap_direct_yield(e).is_some())),
        Statement::ExpressionStatement(es) => {
            if unwrap_direct_yield(&es.expression).is_some() {
                return false;
            }
            if let Expression::AssignmentExpression(ae) = &es.expression
                && unwrap_direct_yield(&ae.right).is_some()
            {
                return false;
            }
            true
        }
        Statement::ReturnStatement(_) | Statement::BreakStatement(_) => false,
        Statement::ContinueStatement(_) => true,
        Statement::IfStatement(ifs) => {
            let then_byp = stmt_can_bypass_yield_to_loop_backedge(&ifs.consequent);
            let else_byp = ifs
                .alternate
                .as_ref()
                .is_none_or(|a| stmt_can_bypass_yield_to_loop_backedge(a));
            then_byp || else_byp
        }
        // An inner loop that doesn't unconditionally yield on entry can execute 0 iterations -> falls through.
        Statement::ForStatement(_) | Statement::WhileStatement(_) => true,
        _ => true,
    }
}

fn stmts_can_bypass_yield(stmts: &[Statement<'_>]) -> bool {
    for s in stmts {
        if !stmt_can_bypass_yield_to_loop_backedge(s) {
            // Every path through `s` either yielded, returned, or broke out of the loop!
            return false;
        }
        // If `s` explicitly executed a `continue` before yielding, that's an immediate bypass!
        if stmt_has_direct_continue_before_yield(s) {
            return true;
        }
    }
    true
}

fn stmt_has_direct_continue_before_yield(stmt: &Statement<'_>) -> bool {
    match stmt {
        Statement::ContinueStatement(_) => true,
        Statement::BlockStatement(b) => {
            for s in &b.body {
                if stmt_has_direct_continue_before_yield(s) {
                    return true;
                }
                if !stmt_can_bypass_yield_to_loop_backedge(s) {
                    return false;
                }
            }
            false
        }
        Statement::IfStatement(ifs) => {
            stmt_has_direct_continue_before_yield(&ifs.consequent)
                || ifs
                    .alternate
                    .as_ref()
                    .is_some_and(|a| stmt_has_direct_continue_before_yield(a))
        }
        _ => false,
    }
}
