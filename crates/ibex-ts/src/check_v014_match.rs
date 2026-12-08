//! Compile-time closed-set UTF-8 byte-string dispatch (`matchBytes`, `matchBytesRange`)
//! (`LLP 0020.018 §3.3`).
//!
//! Lowers closed sets of 1..=256 unique UTF-8 string literals into deduplicated private
//! helper functions using 100% existing IR (`SwitchInt` on length -> distinguishing-byte
//! decision trie -> byte checks -> literal `i32` return in `[-1, K-1]`), requiring zero
//! emitter changes and proving `bounds-eliminated` + `no-trap` + `terminates` + `bit-exact`
//! automatically via Tier-1 DBM and `FnSummary::ret_bounds`.
//!
//! @ref LLP 0020.018#33-compile-time-closed-set-byte-dispatch-matchbytes--matchbytesrange

use std::collections::BTreeMap;

use oxc_ast::ast::*;
use oxc_span::GetSpan;
use rustc_hash::FxHashSet as HashSet;

use crate::check::{Checker, FnCtx};
use crate::check_expr::err_expr;
use crate::check_refine::unwrap_const_assertion;
use crate::ir::*;
use crate::types::*;

const TRIE_KEY_LIMIT: usize = 128;
const MAX_MATCH_KEYS: usize = 4_096;

/// True when a type annotation is omitted, `readonly string[]`, `string[]`,
/// `ReadonlyArray<string>`, or `Array<string>`.
pub(crate) fn is_string_keys_type_ann(ann: Option<&TSTypeAnnotation<'_>>) -> bool {
    let Some(a) = ann else {
        return true;
    };
    let mut t = &a.type_annotation;
    if let TSType::TSTypeOperatorType(op) = t {
        t = &op.type_annotation;
    }
    match t {
        TSType::TSArrayType(arr) => matches!(arr.element_type, TSType::TSStringKeyword(_)),
        TSType::TSTypeReference(tr) => {
            if let TSTypeName::IdentifierReference(id) = &tr.type_name
                && matches!(id.name.as_str(), "ReadonlyArray" | "Array")
                && let Some(ta) = &tr.type_arguments
                && ta.params.len() == 1
            {
                return matches!(ta.params[0], TSType::TSStringKeyword(_));
            }
            false
        }
        _ => false,
    }
}

/// Try parsing a compile-time array of string literals (`["GET", "POST"] as const`).
pub(crate) fn try_parse_string_keys_literal(expr: &Expression<'_>) -> Option<Vec<Vec<u8>>> {
    let inner = unwrap_const_assertion(expr);
    let Expression::ArrayExpression(arr) = inner else {
        return None;
    };
    if arr.elements.is_empty() {
        return None;
    }
    let mut keys = Vec::with_capacity(arr.elements.len());
    for el in &arr.elements {
        match el {
            ArrayExpressionElement::StringLiteral(s) => {
                keys.push(s.value.as_str()?.as_bytes().to_vec());
            }
            _ => return None,
        }
    }
    Some(keys)
}

impl Checker {
    /// Resolve `KEYS` argument in `matchBytes(src, KEYS)` / `matchBytesRange(buf, s, e, KEYS)`.
    fn resolve_match_keys(
        &mut self,
        arg: &Argument<'_>,
        fn_name: &str,
        ctx: &FnCtx,
    ) -> Option<Vec<Vec<u8>>> {
        let Some(expr) = arg.as_expression() else {
            self.diags.error(
                "IBX1141",
                arg.span().start,
                format!("`{fn_name}` keys argument cannot be a spread expression"),
                "Closed-set byte dispatch requires a static compile-time array of string literals.",
                "Pass `[\"GET\", \"POST\"] as const` or a `const KEYS = [...] as const` binding.",
            );
            return None;
        };
        let span = expr.span().start;
        let inner = unwrap_const_assertion(expr);
        let keys = if let Some(lit_keys) = try_parse_string_keys_literal(inner) {
            lit_keys
        } else if let Expression::Identifier(id) = inner {
            if let Some(sym) = self.interner.get(id.name.as_str()) {
                if let Some(k) = ctx.lookup_string_keys(sym) {
                    k.to_vec()
                } else if let Some(k) = self.global_string_keys.get(&sym) {
                    k.clone()
                } else {
                    self.diags.error(
                        "IBX1141",
                        span,
                        format!("`{fn_name}` keys identifier `{}` is not a compile-time string-literal tuple", id.name),
                        "Only `const KEYS = [\"...\"] as const` bindings or inline string-literal arrays are admitted.",
                        "Declare `const KEYS = [\"a\", \"b\"] as const;` with 1..256 unique string literals.",
                    );
                    return None;
                }
            } else {
                self.diags.error(
                    "IBX1141",
                    span,
                    format!("Unknown keys identifier `{}` in `{fn_name}`", id.name),
                    "Only `const KEYS = [\"...\"] as const` bindings or inline string-literal arrays are admitted.",
                    "Declare `const KEYS = [\"a\", \"b\"] as const;` in scope.",
                );
                return None;
            }
        } else {
            self.diags.error(
                "IBX1141",
                span,
                format!("`{fn_name}` keys must be a non-empty compile-time array of string literals"),
                "Closed-set byte dispatch lowers keys statically to a length/byte decision trie.",
                "Pass `[\"a\", \"b\"] as const` or a `const KEYS = [...] as const` binding.",
            );
            return None;
        };

        if keys.is_empty() || keys.len() > MAX_MATCH_KEYS {
            self.diags.error(
                "IBX1141",
                span,
                format!(
                    "`{fn_name}` key set has {} entries (must be between 1 and {MAX_MATCH_KEYS})",
                    keys.len()
                ),
                "Closed-set dispatch supports up to 4,096 static keys (inline decision trie <= 128, sealed ROM table binary search 129..=4,096).",
                "Use between 1 and 4,096 keys, or `@ibex/std/map` for dynamic runtime tables.",
            );
            return None;
        }
        let mut seen: HashSet<&[u8]> = HashSet::default();
        for k in &keys {
            if !seen.insert(k.as_slice()) {
                let s = String::from_utf8_lossy(k);
                self.diags.error(
                    "IBX1141",
                    span,
                    format!("Duplicate key \"{s}\" in `{fn_name}` key set"),
                    "Keys must be unique so match semantics are order-independent across all 7 arms.",
                    "Remove the duplicate string literal from the key list.",
                );
                return None;
            }
        }
        Some(keys)
    }

    /// Check `matchBytes(src, KEYS)` and `matchBytesRange(buf, start, end, KEYS)`.
    pub(crate) fn try_check_match_bytes_call(
        &mut self,
        cname: &str,
        c: &CallExpression<'_>,
        ctx: &mut FnCtx,
    ) -> Option<Expr> {
        let is_range = match cname {
            "matchBytes" => false,
            "matchBytesRange" => true,
            _ => return None,
        };
        let span = c.span.start;
        let expected_args = if is_range { 4 } else { 2 };
        if c.arguments.len() != expected_args {
            self.diags.error(
                "IBX1010",
                span,
                if is_range {
                    "`matchBytesRange(buf, start, end, KEYS)` expects 4 arguments"
                } else {
                    "`matchBytes(src, KEYS)` expects 2 arguments"
                },
                "Closed-set byte dispatch takes a byte buffer (and optional start/end) plus a static string-literal key list.",
                if is_range {
                    "Call `matchBytesRange(buf, start, end, KEYS)`."
                } else {
                    "Call `matchBytes(src, KEYS)`."
                },
            );
            return Some(err_expr(span));
        }

        let buf = self.check_arg_v02(&c.arguments[0], Some(Ty::StrSlice), ctx);
        if !buf.ty.is_byte_source() && buf.ty != Ty::Error {
            self.diags.error(
                "IBX1003",
                buf.span,
                format!(
                    "`{cname}` source must be `StrSlice`, `BytesView`, or `Uint8Array`, found `{}`",
                    buf.ty.display(&self.types)
                ),
                "Closed-set byte dispatch scans contiguous UTF-8 byte slices with zero allocation.",
                "Pass a `StrSlice`, `BytesView`, or `Uint8Array`.",
            );
            return Some(err_expr(span));
        }

        let range_args = if is_range {
            let start = self.check_arg_v02(&c.arguments[1], Some(Ty::I32), ctx);
            let end = self.check_arg_v02(&c.arguments[2], Some(Ty::I32), ctx);
            if !start.ty.is_index_int() && start.ty != Ty::Error {
                self.expect_type(Ty::I32, start.ty, start.span, "`matchBytesRange` start");
            }
            if !end.ty.is_index_int() && end.ty != Ty::Error {
                self.expect_type(Ty::I32, end.ty, end.span, "`matchBytesRange` end");
            }
            Some((start, end))
        } else {
            None
        };

        let keys_arg = &c.arguments[if is_range { 3 } else { 1 }];
        let Some(keys) = self.resolve_match_keys(keys_arg, cname, ctx) else {
            return Some(err_expr(span));
        };
        if buf.ty == Ty::Error {
            return Some(err_expr(span));
        }

        // Canonicalize parameter type: `BytesView` and `StrSlice` share the exact `IbxBytesView` ABI.
        let param_buf_ty = match buf.ty {
            Ty::TypedArray(TaKind::U8) => Ty::TypedArray(TaKind::U8),
            _ => Ty::StrSlice,
        };
        let fn_id = self.get_or_build_match_bytes_fn(is_range, param_buf_ty, &keys, span);
        let call_args = if let Some((start, end)) = range_args {
            let s_i32 = coerce_to_i32(start);
            let e_i32 = coerce_to_i32(end);
            vec![buf, s_i32, e_i32]
        } else {
            vec![buf]
        };
        Some(Expr::unbranded(
            Ty::I32,
            span,
            ExprKind::Call {
                callee: fn_id,
                args: call_args,
            },
        ))
    }

    /// Synthesize (or reuse cached) private length/byte decision-trie helper function.
    fn get_or_build_match_bytes_fn(
        &mut self,
        is_range: bool,
        buf_ty: Ty,
        keys: &[Vec<u8>],
        span: u32,
    ) -> FnId {
        let mut sig_bytes = Vec::new();
        sig_bytes.push(u8::from(is_range));
        sig_bytes.push(u8::from(matches!(buf_ty, Ty::TypedArray(TaKind::U8))));
        for k in keys {
            sig_bytes.extend_from_slice(&(k.len() as u32).to_le_bytes());
            sig_bytes.extend_from_slice(k);
        }
        let digest = crate::trap::sha256_hex(&sig_bytes);
        let cache_key = format!("{}_{}_{}", if is_range { "mbr" } else { "mb" }, sig_bytes[1], &digest[..12]);
        if !self.in_skolem_check
            && let Some(&existing) = self.match_bytes_cache.get(&cache_key)
        {
            return existing;
        }

        let fn_name = format!("ibx_{cache_key}");
        let fn_sym = self.interner.intern(&fn_name);
        let fn_id = FnId((self.fn_sigs.len() + self.synthetic_fns.len()) as u32);

        let mut locals = Vec::new();
        let buf_sym = self.interner.intern("__mb_buf");
        let buf_lid = LocalId(0);
        locals.push(LocalDecl {
            id: buf_lid,
            name: "__mb_buf".to_owned(),
            sym: buf_sym,
            ty: buf_ty,
            is_const: true,
            is_param: true,
            is_readonly: true,
            param_mode: ParamMode::In,
            range: None,
            brand: None,
            is_capture: false,
            arena_origin: None,
        });

        let mut params = vec![buf_lid];
        let mut body = Vec::new();
        let (start_lid_opt, end_lid_opt, len_expr) = if is_range {
            let s_sym = self.interner.intern("__mb_start");
            let e_sym = self.interner.intern("__mb_end");
            let l_sym = self.interner.intern("__mb_len");
            let s_lid = LocalId(1);
            let e_lid = LocalId(2);
            let l_lid = LocalId(3);
            for (lid, nm, sym, is_p) in [
                (s_lid, "__mb_start", s_sym, true),
                (e_lid, "__mb_end", e_sym, true),
                (l_lid, "__mb_len", l_sym, false),
            ] {
                locals.push(LocalDecl {
                    id: lid,
                    name: nm.to_owned(),
                    sym,
                    ty: Ty::I32,
                    is_const: true,
                    is_param: is_p,
                    is_readonly: false,
                    param_mode: ParamMode::In,
                    range: None,
                    brand: None,
                    is_capture: false,
                    arena_origin: None,
                });
            }
            params.push(s_lid);
            params.push(e_lid);
            // `if (start < 0 || start > end || end > buf.length) return -1;`
            let guard = mk_or(
                mk_or(
                    mk_cmp(BinOp::Lt, mk_local(s_lid, Ty::I32, span), mk_i32(0, span), span),
                    mk_cmp(BinOp::Gt, mk_local(s_lid, Ty::I32, span), mk_local(e_lid, Ty::I32, span), span),
                    span,
                ),
                mk_cmp(
                    BinOp::Gt,
                    mk_local(e_lid, Ty::I32, span),
                    Expr::unbranded(Ty::I32, span, ExprKind::LengthGet { buf: Box::new(mk_local(buf_lid, buf_ty, span)) }),
                    span,
                ),
                span,
            );
            body.push(Stmt::If {
                cond: guard,
                then_body: vec![mk_ret_i32(-1, span)],
                else_body: Vec::new(),
                then_braced: true,
                else_braced: false,
                span,
            });
            // `const __mb_len: i32 = end - start;`
            body.push(Stmt::Let {
                local: l_lid,
                init: Expr::unbranded(
                    Ty::I32,
                    span,
                    ExprKind::I53Bin {
                        op: BinOp::Sub,
                        left: Box::new(mk_local(e_lid, Ty::I32, span)),
                        right: Box::new(mk_local(s_lid, Ty::I32, span)),
                        unchecked: false,
                        spec_exact: false,
                    },
                ),
                span,
            });
            (Some(s_lid), Some(e_lid), mk_local(l_lid, Ty::I32, span))
        } else {
            let len_e = Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::LengthGet {
                    buf: Box::new(mk_local(buf_lid, buf_ty, span)),
                },
            );
            (None, None, len_e)
        };

        if keys.len() > TRIE_KEY_LIMIT {
            self.emit_rom_bsearch_match_body(
                &fn_name,
                buf_lid,
                buf_ty,
                start_lid_opt,
                len_expr,
                keys,
                span,
                &mut locals,
                &mut body,
            );
        } else {
            // Group keys by exact UTF-8 byte length.
            let mut by_len: BTreeMap<usize, Vec<(i32, &[u8])>> = BTreeMap::new();
            for (idx, k) in keys.iter().enumerate() {
                by_len.entry(k.len()).or_default().push((idx as i32, k.as_slice()));
            }

            let mut len_arms = Vec::with_capacity(by_len.len());
            for (len, cands) in by_len {
                let mut arm_stmts = Vec::new();
                if len > 0
                    && let (Some(s_lid), Some(e_lid)) = (start_lid_opt, end_lid_opt)
                {
                    let l_i32 = len as i32;
                    let dbm_bridge = mk_or(
                        mk_cmp(BinOp::Lt, mk_local(e_lid, Ty::I32, span), mk_i32(l_i32, span), span),
                        mk_cmp(
                            BinOp::Gt,
                            mk_local(s_lid, Ty::I32, span),
                            Expr::unbranded(
                                Ty::I32,
                                span,
                                ExprKind::I53Bin {
                                    op: BinOp::Sub,
                                    left: Box::new(mk_local(e_lid, Ty::I32, span)),
                                    right: Box::new(mk_i32(l_i32, span)),
                                    unchecked: false,
                                    spec_exact: false,
                                },
                            ),
                            span,
                        ),
                        span,
                    );
                    arm_stmts.push(Stmt::If {
                        cond: dbm_bridge,
                        then_body: vec![mk_ret_i32(-1, span)],
                        else_body: Vec::new(),
                        then_braced: true,
                        else_braced: false,
                        span,
                    });
                }
                let mut checked = vec![false; len];
                build_byte_trie(
                    buf_lid,
                    buf_ty,
                    start_lid_opt,
                    &cands,
                    &mut checked,
                    span,
                    &mut arm_stmts,
                );
                len_arms.push((len as i32, arm_stmts));
            }

            body.push(Stmt::SwitchInt {
                scrutinee: len_expr,
                arms: len_arms,
                default_body: vec![mk_ret_i32(-1, span)],
                exhaustive_proved: false,
                span,
            });
        }

        let req = CertReq {
            no_alloc: true,
            bounds_eliminated: true,
            no_trap: true,
            total: true,
            bit_exact: true,
            ..CertReq::default()
        };

        self.synthetic_fns.push(crate::ir::Function {
            id: fn_id,
            name: fn_name,
            sym: fn_sym,
            exported: false,
            params,
            ret_ty: Ty::I32,
            ret_range: None,
            ret_brand: None,
            body_open_brace_end: span,
            locals,
            body,
            req,
            entry_exclusivity_pairs: Vec::new(),
            guaranteed_disjoint_pairs: Vec::new(),
            written_params: Vec::new(),
            unchecked_depends_on_requires: false,
            unchecked_ok_under_boundary: false,
            is_monomorph_clone: false,
            is_synthetic_cb: false,
            is_comptime_only: false,
            max_out_specs: Vec::new(),
            bundle_params: Vec::new(),
            source_template_sym: None,
            span,
        });

        if !self.in_skolem_check {
            self.match_bytes_cache.insert(cache_key, fn_id);
        }
        fn_id
    }

    /// Lower large closed key sets (`129..=4,096` keys) to sealed ROM `ConstTable`s plus one
    /// fixed O(1)-size binary-search loop (`LLP 0020.019 §3.5`).
    #[allow(clippy::too_many_arguments)]
    fn emit_rom_bsearch_match_body(
        &mut self,
        fn_name: &str,
        buf_lid: LocalId,
        buf_ty: Ty,
        start_lid_opt: Option<LocalId>,
        len_expr: Expr,
        keys: &[Vec<u8>],
        span: u32,
        locals: &mut Vec<LocalDecl>,
        body: &mut Vec<Stmt>,
    ) {
        let mut sorted: Vec<(i32, &[u8])> = keys
            .iter()
            .enumerate()
            .map(|(i, k)| (i as i32, k.as_slice()))
            .collect();
        sorted.sort_by(|a, b| a.1.len().cmp(&b.1.len()).then_with(|| a.1.cmp(b.1)));

        let k_count = sorted.len() as i32;
        let min_klen = sorted.first().map_or(0, |x| x.1.len() as i32);
        let max_klen = sorted.last().map_or(0, |x| x.1.len() as i32);
        let mut packed_bytes: Vec<u8> = Vec::new();
        let mut offs: Vec<i32> = Vec::with_capacity(sorted.len());
        let mut lens: Vec<i32> = Vec::with_capacity(sorted.len());
        let mut ids: Vec<i32> = Vec::with_capacity(sorted.len());
        for (orig_idx, kb) in &sorted {
            offs.push(packed_bytes.len() as i32);
            lens.push(kb.len() as i32);
            ids.push(*orig_idx);
            packed_bytes.extend_from_slice(kb);
        }
        if packed_bytes.is_empty() {
            packed_bytes.push(0);
        }

        let g_bytes = self.push_rom_match_global(
            &format!("{fn_name}_bytes"),
            Ty::TypedArray(TaKind::U8),
            ConstTableData::U8(packed_bytes),
            span,
        );
        let g_offs = self.push_rom_match_global(
            &format!("{fn_name}_offs"),
            Ty::TypedArray(TaKind::I32),
            ConstTableData::I32(offs),
            span,
        );
        let g_lens = self.push_rom_match_global(
            &format!("{fn_name}_lens"),
            Ty::TypedArray(TaKind::I32),
            ConstTableData::I32(lens),
            span,
        );
        let g_ids = self.push_rom_match_global(
            &format!("{fn_name}_ids"),
            Ty::TypedArray(TaKind::I32),
            ConstTableData::I32(ids),
            span,
        );

        let mut add_i32_local = |name: &str, is_const: bool| -> LocalId {
            let lid = LocalId(locals.len() as u32);
            let sym = self.interner.intern(name);
            locals.push(LocalDecl {
                id: lid,
                name: name.to_owned(),
                sym,
                ty: Ty::I32,
                is_const,
                is_param: false,
                is_readonly: false,
                param_mode: ParamMode::In,
                range: None,
                brand: None,
                is_capture: false,
                arena_origin: None,
            });
            lid
        };

        let len_lid = add_i32_local("mb_len", true);
        let lo_lid = add_i32_local("mb_lo", false);
        let hi_lid = add_i32_local("mb_hi", false);
        let step_lid = add_i32_local("mb_step", false);
        let mid_lid = add_i32_local("mb_mid", true);
        let klen_lid = add_i32_local("mb_klen", true);
        let koff_lid = add_i32_local("mb_koff", true);
        let cmp_lid = add_i32_local("mb_cmp", false);
        let i_lid = add_i32_local("mb_i", false);
        let bi_lid = add_i32_local("mb_bi", true);
        let qi_lid = add_i32_local("mb_qi", true);
        let a_lid = add_i32_local("mb_a", true);
        let b_lid = add_i32_local("mb_b", true);
        let id_lid = add_i32_local("mb_id", true);

        body.push(Stmt::Let { local: len_lid, init: len_expr, span });
        body.push(Stmt::If {
            cond: mk_or(
                mk_cmp(BinOp::Lt, mk_local(len_lid, Ty::I32, span), mk_i32(min_klen, span), span),
                mk_cmp(BinOp::Gt, mk_local(len_lid, Ty::I32, span), mk_i32(max_klen, span), span),
                span,
            ),
            then_body: vec![mk_ret_i32(-1, span)],
            else_body: Vec::new(),
            then_braced: true,
            else_braced: false,
            span,
        });
        body.push(Stmt::Let { local: lo_lid, init: mk_i32(0, span), span });
        body.push(Stmt::Let { local: hi_lid, init: mk_i32(k_count, span), span });

        let mk_glob = |gid: GlobalId, ty: Ty| Expr::unbranded(ty, span, ExprKind::Global(gid));
        let mk_idx = |arr: Expr, idx: Expr| {
            Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::IndexGet {
                    buf: Box::new(arr),
                    index: Box::new(idx),
                    unchecked: false,
                },
            )
        };
        let mk_wrap_add = |l: Expr, r: Expr| {
            Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::Bin { op: BinOp::Add, left: Box::new(l), right: Box::new(r) },
            )
        };

        // Inner counted byte-comparison loop `for (let i = 0; i < len; i++)`.
        let bi_init = match start_lid_opt {
            Some(s_lid) => mk_wrap_add(mk_local(s_lid, Ty::I32, span), mk_local(i_lid, Ty::I32, span)),
            None => mk_local(i_lid, Ty::I32, span),
        };
        let qi_init = mk_wrap_add(mk_local(koff_lid, Ty::I32, span), mk_local(i_lid, Ty::I32, span));
        let buf_len_e = Expr::unbranded(
            Ty::I32,
            span,
            ExprKind::LengthGet { buf: Box::new(mk_local(buf_lid, buf_ty, span)) },
        );
        let bytes_len_e = Expr::unbranded(
            Ty::I32,
            span,
            ExprKind::LengthGet { buf: Box::new(mk_glob(g_bytes, Ty::TypedArray(TaKind::U8))) },
        );
        let inner_guard = mk_or(
            mk_or(
                mk_cmp(BinOp::Lt, mk_local(bi_lid, Ty::I32, span), mk_i32(0, span), span),
                mk_cmp(BinOp::Ge, mk_local(bi_lid, Ty::I32, span), buf_len_e, span),
                span,
            ),
            mk_or(
                mk_cmp(BinOp::Lt, mk_local(qi_lid, Ty::I32, span), mk_i32(0, span), span),
                mk_cmp(BinOp::Ge, mk_local(qi_lid, Ty::I32, span), bytes_len_e, span),
                span,
            ),
            span,
        );
        let inner_body = vec![
            Stmt::Let { local: bi_lid, init: bi_init, span },
            Stmt::Let { local: qi_lid, init: qi_init, span },
            Stmt::If {
                cond: inner_guard,
                then_body: vec![mk_ret_i32(-1, span)],
                else_body: Vec::new(),
                then_braced: true,
                else_braced: false,
                span,
            },
            Stmt::Let {
                local: a_lid,
                init: mk_idx(mk_local(buf_lid, buf_ty, span), mk_local(bi_lid, Ty::I32, span)),
                span,
            },
            Stmt::Let {
                local: b_lid,
                init: mk_idx(mk_glob(g_bytes, Ty::TypedArray(TaKind::U8)), mk_local(qi_lid, Ty::I32, span)),
                span,
            },
            Stmt::If {
                cond: mk_cmp(BinOp::Neq, mk_local(a_lid, Ty::I32, span), mk_local(b_lid, Ty::I32, span), span),
                then_body: vec![
                    Stmt::Assign {
                        local: cmp_lid,
                        value: Expr::unbranded(
                            Ty::I32,
                            span,
                            ExprKind::Ternary {
                                cond: Box::new(mk_cmp(
                                    BinOp::Lt,
                                    mk_local(a_lid, Ty::I32, span),
                                    mk_local(b_lid, Ty::I32, span),
                                    span,
                                )),
                                then_expr: Box::new(mk_i32(-1, span)),
                                else_expr: Box::new(mk_i32(1, span)),
                            },
                        ),
                        span,
                    },
                    Stmt::Break { span },
                ],
                else_body: Vec::new(),
                then_braced: true,
                else_braced: false,
                span,
            },
        ];

        // Outer counted binary-search loop `for (let step = 0; step < 13; step++)` (2^13 = 8192 > 4096).
        let mid_init = Expr::unbranded(
            Ty::I32,
            span,
            ExprKind::Bin {
                op: BinOp::Shr,
                left: Box::new(mk_wrap_add(mk_local(lo_lid, Ty::I32, span), mk_local(hi_lid, Ty::I32, span))),
                right: Box::new(mk_i32(1, span)),
            },
        );
        let outer_body = vec![
            Stmt::If {
                cond: mk_or(
                    mk_or(
                        mk_cmp(BinOp::Lt, mk_local(lo_lid, Ty::I32, span), mk_i32(0, span), span),
                        mk_cmp(BinOp::Gt, mk_local(hi_lid, Ty::I32, span), mk_i32(k_count, span), span),
                        span,
                    ),
                    mk_cmp(BinOp::Ge, mk_local(lo_lid, Ty::I32, span), mk_local(hi_lid, Ty::I32, span), span),
                    span,
                ),
                then_body: vec![Stmt::Break { span }],
                else_body: Vec::new(),
                then_braced: true,
                else_braced: false,
                span,
            },
            Stmt::Let { local: mid_lid, init: mid_init, span },
            Stmt::If {
                cond: mk_or(
                    mk_cmp(BinOp::Lt, mk_local(mid_lid, Ty::I32, span), mk_i32(0, span), span),
                    mk_cmp(BinOp::Ge, mk_local(mid_lid, Ty::I32, span), mk_i32(k_count, span), span),
                    span,
                ),
                then_body: vec![Stmt::Break { span }],
                else_body: Vec::new(),
                then_braced: true,
                else_braced: false,
                span,
            },
            Stmt::Let {
                local: klen_lid,
                init: mk_idx(mk_glob(g_lens, Ty::TypedArray(TaKind::I32)), mk_local(mid_lid, Ty::I32, span)),
                span,
            },
            Stmt::If {
                cond: mk_cmp(BinOp::Lt, mk_local(len_lid, Ty::I32, span), mk_local(klen_lid, Ty::I32, span), span),
                then_body: vec![
                    Stmt::Assign { local: hi_lid, value: mk_local(mid_lid, Ty::I32, span), span },
                    Stmt::Continue { span },
                ],
                else_body: Vec::new(),
                then_braced: true,
                else_braced: false,
                span,
            },
            Stmt::If {
                cond: mk_cmp(BinOp::Gt, mk_local(len_lid, Ty::I32, span), mk_local(klen_lid, Ty::I32, span), span),
                then_body: vec![
                    Stmt::Assign {
                        local: lo_lid,
                        value: mk_wrap_add(mk_local(mid_lid, Ty::I32, span), mk_i32(1, span)),
                        span,
                    },
                    Stmt::Continue { span },
                ],
                else_body: Vec::new(),
                then_braced: true,
                else_braced: false,
                span,
            },
            Stmt::Let {
                local: koff_lid,
                init: mk_idx(mk_glob(g_offs, Ty::TypedArray(TaKind::I32)), mk_local(mid_lid, Ty::I32, span)),
                span,
            },
            Stmt::Let { local: cmp_lid, init: mk_i32(0, span), span },
            Stmt::ForCounted(CountedFor {
                iv: i_lid,
                iv_ty: Ty::I32,
                init: mk_i32(0, span),
                limit: mk_local(len_lid, Ty::I32, span),
                limit_buf: None,
                inclusive: false,
                step: 1,
                body: inner_body,
                req: CertReq::default(),
                cert: LoopCert::default(),
                body_open_brace_end: None,
                span,
            }),
            Stmt::If {
                cond: mk_cmp(BinOp::Eq, mk_local(cmp_lid, Ty::I32, span), mk_i32(0, span), span),
                then_body: vec![
                    Stmt::Let {
                        local: id_lid,
                        init: mk_idx(mk_glob(g_ids, Ty::TypedArray(TaKind::I32)), mk_local(mid_lid, Ty::I32, span)),
                        span,
                    },
                    Stmt::If {
                        cond: mk_and(
                            mk_cmp(BinOp::Ge, mk_local(id_lid, Ty::I32, span), mk_i32(0, span), span),
                            mk_cmp(BinOp::Lt, mk_local(id_lid, Ty::I32, span), mk_i32(k_count, span), span),
                            span,
                        ),
                        then_body: vec![Stmt::Return {
                            value: Some(mk_local(id_lid, Ty::I32, span)),
                            span,
                        }],
                        else_body: Vec::new(),
                        then_braced: true,
                        else_braced: false,
                        span,
                    },
                    mk_ret_i32(-1, span),
                ],
                else_body: Vec::new(),
                then_braced: true,
                else_braced: false,
                span,
            },
            Stmt::If {
                cond: mk_cmp(BinOp::Lt, mk_local(cmp_lid, Ty::I32, span), mk_i32(0, span), span),
                then_body: vec![Stmt::Assign {
                    local: hi_lid,
                    value: mk_local(mid_lid, Ty::I32, span),
                    span,
                }],
                else_body: vec![Stmt::Assign {
                    local: lo_lid,
                    value: mk_wrap_add(mk_local(mid_lid, Ty::I32, span), mk_i32(1, span)),
                    span,
                }],
                then_braced: true,
                else_braced: true,
                span,
            },
        ];

        body.push(Stmt::ForCounted(CountedFor {
            iv: step_lid,
            iv_ty: Ty::I32,
            init: mk_i32(0, span),
            limit: mk_i32(13, span),
            limit_buf: None,
            inclusive: false,
            step: 1,
            body: outer_body,
            req: CertReq::default(),
            cert: LoopCert::default(),
            body_open_brace_end: None,
            span,
        }));
        body.push(mk_ret_i32(-1, span));
    }

    fn push_rom_match_global(
        &mut self,
        name: &str,
        ty: Ty,
        data: ConstTableData,
        span: u32,
    ) -> GlobalId {
        let sym = self.interner.intern(name);
        if let Some(&gid) = self.global_by_sym.get(&sym) {
            return gid;
        }
        let gid = GlobalId(self.globals.len() as u32);
        self.global_by_sym.insert(sym, gid);
        self.globals.push(GlobalDecl {
            id: gid,
            name: name.to_owned(),
            sym,
            ty,
            is_const: true,
            exported: false,
            is_readonly: true,
            range: None,
            brand: None,
            init: Expr::unbranded(ty, span, ExprKind::ConstTable(data)),
            span,
        });
        gid
    }
}

fn build_byte_trie(
    buf_lid: LocalId,
    buf_ty: Ty,
    start_lid: Option<LocalId>,
    cands: &[(i32, &[u8])],
    checked: &mut [bool],
    span: u32,
    out: &mut Vec<Stmt>,
) {
    if cands.is_empty() {
        out.push(mk_ret_i32(-1, span));
        return;
    }
    if cands.len() == 1 {
        let (orig_idx, key) = cands[0];
        for (k, &b) in key.iter().enumerate() {
            if checked[k] {
                continue;
            }
            let idx_e = mk_byte_idx(start_lid, k as i32, span);
            let get_e = Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::IndexGet {
                    buf: Box::new(mk_local(buf_lid, buf_ty, span)),
                    index: Box::new(idx_e),
                    unchecked: false,
                },
            );
            out.push(Stmt::If {
                cond: mk_cmp(BinOp::Neq, get_e, mk_i32(i32::from(b), span), span),
                then_body: vec![mk_ret_i32(-1, span)],
                else_body: Vec::new(),
                then_braced: true,
                else_braced: false,
                span,
            });
        }
        out.push(mk_ret_i32(orig_idx, span));
        return;
    }

    // Choose unchecked byte position with maximum fan-out (smallest offset tie-break).
    let mut best_pos = 0usize;
    let mut best_fanout = 0usize;
    for (pos, &was_checked) in checked.iter().enumerate() {
        if was_checked {
            continue;
        }
        let mut distinct = [false; 256];
        let mut fanout = 0usize;
        for &(_, k) in cands {
            let b = k[pos] as usize;
            if !distinct[b] {
                distinct[b] = true;
                fanout += 1;
            }
        }
        if fanout > best_fanout {
            best_fanout = fanout;
            best_pos = pos;
        }
    }

    let mut groups: BTreeMap<u8, Vec<(i32, &[u8])>> = BTreeMap::new();
    for &c in cands {
        groups.entry(c.1[best_pos]).or_default().push(c);
    }

    checked[best_pos] = true;
    let mut arms = Vec::with_capacity(groups.len());
    for (byte_val, sub) in groups {
        let mut sub_body = Vec::new();
        build_byte_trie(buf_lid, buf_ty, start_lid, &sub, checked, span, &mut sub_body);
        arms.push((i32::from(byte_val), sub_body));
    }
    checked[best_pos] = false;

    let idx_e = mk_byte_idx(start_lid, best_pos as i32, span);
    let scrutinee = Expr::unbranded(
        Ty::I32,
        span,
        ExprKind::IndexGet {
            buf: Box::new(mk_local(buf_lid, buf_ty, span)),
            index: Box::new(idx_e),
            unchecked: false,
        },
    );
    out.push(Stmt::SwitchInt {
        scrutinee,
        arms,
        default_body: vec![mk_ret_i32(-1, span)],
        exhaustive_proved: false,
        span,
    });
}

fn coerce_to_i32(e: Expr) -> Expr {
    if e.ty == Ty::I32 || e.ty == Ty::Error {
        e
    } else {
        let sp = e.span;
        Expr::unbranded(
            Ty::I32,
            sp,
            ExprKind::Cast {
                to: Ty::I32,
                arg: Box::new(e),
                mode: CastMode::Wrap,
            },
        )
    }
}

fn mk_byte_idx(start_lid: Option<LocalId>, k: i32, span: u32) -> Expr {
    match start_lid {
        None => mk_i32(k, span),
        Some(s) if k == 0 => mk_local(s, Ty::I32, span),
        Some(s) => Expr::unbranded(
            Ty::I32,
            span,
            ExprKind::I53Bin {
                op: BinOp::Add,
                left: Box::new(mk_local(s, Ty::I32, span)),
                right: Box::new(mk_i32(k, span)),
                unchecked: false,
                spec_exact: false,
            },
        ),
    }
}

fn mk_local(id: LocalId, ty: Ty, span: u32) -> Expr {
    Expr::unbranded(ty, span, ExprKind::Local(id))
}

fn mk_i32(v: i32, span: u32) -> Expr {
    Expr::unbranded(Ty::I32, span, ExprKind::LitI32(v))
}

fn mk_ret_i32(v: i32, span: u32) -> Stmt {
    Stmt::Return {
        value: Some(mk_i32(v, span)),
        span,
    }
}

fn mk_cmp(op: BinOp, left: Expr, right: Expr, span: u32) -> Expr {
    Expr::unbranded(
        Ty::Bool,
        span,
        ExprKind::Bin {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
    )
}

fn mk_or(left: Expr, right: Expr, span: u32) -> Expr {
    Expr::unbranded(
        Ty::Bool,
        span,
        ExprKind::Bin {
            op: BinOp::Or,
            left: Box::new(left),
            right: Box::new(right),
        },
    )
}

fn mk_and(left: Expr, right: Expr, span: u32) -> Expr {
    Expr::unbranded(
        Ty::Bool,
        span,
        ExprKind::Bin {
            op: BinOp::And,
            left: Box::new(left),
            right: Box::new(right),
        },
    )
}
