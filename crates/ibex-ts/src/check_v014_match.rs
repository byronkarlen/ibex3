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

const MAX_MATCH_KEYS: usize = 256;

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
                "Closed-set dispatch bounds the generated decision trie to at most 256 static keys.",
                "Use between 1 and 256 keys, or `@ibex/std/map` for larger dynamic tables.",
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
                // Establish `end >= len && start <= end - len` in 2-variable DBM so every
                // `buf[start + k]` (`0 <= k < len`) proves `bounds-eliminated` + `no-trap`.
                // LLVM/Clang folds this check away since `end - start == len && start >= 0`.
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
            is_monomorph_clone: false,
            is_synthetic_cb: false,
            source_template_sym: None,
            span,
        });

        if !self.in_skolem_check {
            self.match_bytes_cache.insert(cache_key, fn_id);
        }
        fn_id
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
