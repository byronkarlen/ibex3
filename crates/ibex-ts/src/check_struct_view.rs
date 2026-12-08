//! Zero-copy mutable `StructView<Row>` frontend checking & lowering (`LLP 0020.015 §2`).
//!
//! Keeps the export boundary as standard `In<Uint8Array>` / `InOut<Uint8Array>` / `Out<Uint8Array>`
//! across all 7 arms and FFI targets, and lowers `openStructView<Row>(buf, LAYOUT)` /
//! `openPackedStructView<Row>(buf, LAYOUT)` directly onto `BinaryRead`/`BinaryWrite`/`IndexGet`/
//! `IndexAssign` with `i53` scaled byte offsets discharged by Tier-1 Farkas proofs.

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Checker, FnCtx};
use crate::check_expr::err_expr;
use crate::ir::*;
use crate::types::*;

/// Maximum row stride permitted for `StructView<Row>` so `i32 * stride + off` never overflows `i53`.
pub(crate) const STRUCT_VIEW_MAX_STRIDE: u32 = 65_536;

/// Canonical trap message emitted on `byteLength % stride != 0` (`IBX_TRAP_SLAB` / `RangeError`).
pub(crate) const STRUCT_VIEW_STRIDE_TRAP_MSG: &str =
    "StructView byteLength must be a multiple of row stride";

/// Bit-complete scalar storage kinds admitted in `StructView<Row>` (`LLP 0020.015 §2.2`).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(crate) enum StructViewKind {
    Bool,
    I8,
    U8,
    I16,
    U16,
    I32,
    U32,
    F32,
    I64,
    U64,
    F64,
}

impl StructViewKind {
    pub(crate) fn parse(s: &str) -> Option<Self> {
        match s {
            "bool" => Some(Self::Bool),
            "i8" => Some(Self::I8),
            "u8" => Some(Self::U8),
            "i16" => Some(Self::I16),
            "u16" => Some(Self::U16),
            "i32" => Some(Self::I32),
            "u32" => Some(Self::U32),
            "f32" => Some(Self::F32),
            "i64" => Some(Self::I64),
            "u64" => Some(Self::U64),
            "f64" => Some(Self::F64),
            _ => None,
        }
    }

    pub(crate) const fn byte_width(self) -> u32 {
        match self {
            Self::Bool | Self::I8 | Self::U8 => 1,
            Self::I16 | Self::U16 => 2,
            Self::I32 | Self::U32 | Self::F32 => 4,
            Self::I64 | Self::U64 | Self::F64 => 8,
        }
    }

    pub(crate) const fn c_align(self) -> u32 {
        self.byte_width()
    }

    pub(crate) const fn expected_row_ty(self) -> Ty {
        match self {
            Self::Bool => Ty::Bool,
            Self::I8 | Self::I16 | Self::I32 => Ty::I32,
            Self::U8 | Self::U16 | Self::U32 => Ty::U32,
            Self::F32 | Self::F64 => Ty::F64,
            Self::I64 => Ty::I64,
            Self::U64 => Ty::U64,
        }
    }

    pub(crate) const fn binary_kind(self) -> Option<BinaryKind> {
        match self {
            Self::Bool | Self::I8 | Self::U8 => None,
            Self::I16 => Some(BinaryKind::I16),
            Self::U16 => Some(BinaryKind::U16),
            Self::I32 => Some(BinaryKind::I32),
            Self::U32 => Some(BinaryKind::U32),
            Self::F32 => Some(BinaryKind::F32),
            Self::I64 => Some(BinaryKind::I64),
            Self::U64 => Some(BinaryKind::U64),
            Self::F64 => Some(BinaryKind::F64),
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct StructViewLayoutEntry {
    pub name: String,
    pub kind: StructViewKind,
    pub kind_str: String,
    pub span: u32,
}

#[derive(Clone, Debug)]
pub(crate) struct StructViewFieldLayout {
    pub name: String,
    pub sym: SymId,
    pub field_idx: usize,
    pub kind: StructViewKind,
    pub ty: Ty,
    pub offset: u32,
}

#[derive(Clone, Debug)]
pub(crate) struct StructViewLayout {
    pub sid: StructId,
    pub stride: u32,
    pub fields: Vec<StructViewFieldLayout>,
    pub padding_offsets: Vec<u32>,
}

#[derive(Clone, Debug)]
pub(crate) struct StructViewBinding {
    pub buf_expr: Expr,
    pub buf_is_readonly: bool,
    pub len_local: LocalId,
    pub layout: StructViewLayout,
}

fn unwrap_const_assertion<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSSatisfiesExpression(s) => expr = &s.expression,
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            _ => return expr,
        }
    }
}

pub(crate) fn is_struct_view_layout_type_ann(ann: Option<&TSTypeAnnotation<'_>>) -> bool {
    let Some(a) = ann else {
        return true;
    };
    let mut t = &a.type_annotation;
    if let TSType::TSTypeOperatorType(op) = t {
        t = &op.type_annotation;
    }
    if let TSType::TSArrayType(arr) = t
        && let TSType::TSTypeReference(tr) = &arr.element_type
        && let TSTypeName::IdentifierReference(id) = &tr.type_name
    {
        return id.name.as_str() == "StructViewLayoutEntry";
    }
    false
}

/// Parse a `const LAYOUT = [["x", "f32"], ["y", "f32"], ...] as const` struct-view descriptor.
pub(crate) fn try_parse_struct_view_layout_literal(
    expr: &Expression<'_>,
) -> Option<Vec<StructViewLayoutEntry>> {
    let Expression::ArrayExpression(arr) = unwrap_const_assertion(expr) else {
        return None;
    };
    if arr.elements.is_empty() {
        return None;
    }
    let mut out = Vec::with_capacity(arr.elements.len());
    for elem in &arr.elements {
        let el_expr = elem.as_expression()?;
        let Expression::ArrayExpression(tup) = unwrap_const_assertion(el_expr) else {
            return None;
        };
        if tup.elements.len() != 2 {
            return None;
        }
        let name = tup.elements[0].as_expression().and_then(|e| {
            if let Expression::StringLiteral(s) = unwrap_const_assertion(e) {
                s.value.as_str().map(str::to_owned)
            } else {
                None
            }
        })?;
        let kind_str = tup.elements[1].as_expression().and_then(|e| {
            if let Expression::StringLiteral(s) = unwrap_const_assertion(e) {
                s.value.as_str().map(str::to_owned)
            } else {
                None
            }
        })?;
        let kind = StructViewKind::parse(&kind_str)?;
        out.push(StructViewLayoutEntry {
            name,
            kind,
            kind_str,
            span: tup.span.start,
        });
    }
    Some(out)
}

fn align_up(v: u32, align: u32) -> u32 {
    if align <= 1 {
        v
    } else {
        (v + align - 1) & !(align - 1)
    }
}

fn make_sv_byte_offset(idx: &Expr, stride: u32, field_off: u32, span: u32) -> Expr {
    let safe_i32_idx = matches!(idx.ty, Ty::I32 | Ty::U32);
    let idx_i53 = if idx.ty == Ty::I53 {
        idx.clone()
    } else {
        Expr::unbranded(
            Ty::I53,
            span,
            ExprKind::Cast {
                to: Ty::I53,
                arg: Box::new(idx.clone()),
                mode: CastMode::Wrap,
            },
        )
    };
    let scaled = if stride == 1 {
        idx_i53
    } else {
        Expr::unbranded(
            Ty::I53,
            span,
            ExprKind::I53Bin {
                op: BinOp::Mul,
                left: Box::new(idx_i53),
                right: Box::new(Expr::unbranded(Ty::I53, span, ExprKind::LitI53(stride as i64))),
                unchecked: safe_i32_idx,
                spec_exact: false,
            },
        )
    };
    if field_off == 0 {
        scaled
    } else {
        Expr::unbranded(
            Ty::I53,
            span,
            ExprKind::I53Bin {
                op: BinOp::Add,
                left: Box::new(scaled),
                right: Box::new(Expr::unbranded(Ty::I53, span, ExprKind::LitI53(field_off as i64))),
                unchecked: safe_i32_idx,
                spec_exact: false,
            },
        )
    }
}

pub(crate) fn emit_sv_field_read(
    binding: &StructViewBinding,
    field: &StructViewFieldLayout,
    idx: &Expr,
    span: u32,
) -> Expr {
    let off = make_sv_byte_offset(idx, binding.layout.stride, field.offset, span);
    match field.kind {
        StructViewKind::Bool => {
            let byte = Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::IndexGet {
                    buf: Box::new(binding.buf_expr.clone()),
                    index: Box::new(off),
                    unchecked: false,
                },
            );
            Expr::unbranded(
                Ty::Bool,
                span,
                ExprKind::Bin {
                    op: BinOp::Neq,
                    left: Box::new(byte),
                    right: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(0))),
                },
            )
        }
        StructViewKind::U8 => {
            let byte = Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::IndexGet {
                    buf: Box::new(binding.buf_expr.clone()),
                    index: Box::new(off),
                    unchecked: false,
                },
            );
            Expr::unbranded(
                Ty::U32,
                span,
                ExprKind::Cast {
                    to: Ty::U32,
                    arg: Box::new(byte),
                    mode: CastMode::Wrap,
                },
            )
        }
        StructViewKind::I8 => {
            let byte = Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::IndexGet {
                    buf: Box::new(binding.buf_expr.clone()),
                    index: Box::new(off),
                    unchecked: false,
                },
            );
            let shl = Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::Bin {
                    op: BinOp::Shl,
                    left: Box::new(byte),
                    right: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(24))),
                },
            );
            Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::Bin {
                    op: BinOp::Shr,
                    left: Box::new(shl),
                    right: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(24))),
                },
            )
        }
        StructViewKind::U16 => {
            let raw = Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::BinaryRead {
                    kind: BinaryKind::U16,
                    buf: Box::new(binding.buf_expr.clone()),
                    offset: Box::new(off),
                    unchecked: false,
                },
            );
            Expr::unbranded(
                Ty::U32,
                span,
                ExprKind::Cast {
                    to: Ty::U32,
                    arg: Box::new(raw),
                    mode: CastMode::Wrap,
                },
            )
        }
        other => {
            let bk = other.binary_kind().expect("multi-byte kind");
            Expr::unbranded(
                bk.val_ty(),
                span,
                ExprKind::BinaryRead {
                    kind: bk,
                    buf: Box::new(binding.buf_expr.clone()),
                    offset: Box::new(off),
                    unchecked: false,
                },
            )
        }
    }
}

pub(crate) fn emit_sv_field_write(
    binding: &StructViewBinding,
    field: &StructViewFieldLayout,
    idx: &Expr,
    value: Expr,
    span: u32,
) -> Stmt {
    let off = make_sv_byte_offset(idx, binding.layout.stride, field.offset, span);
    match field.kind {
        StructViewKind::Bool => {
            let bval = Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::Ternary {
                    cond: Box::new(value),
                    then_expr: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(1))),
                    else_expr: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(0))),
                },
            );
            Stmt::IndexAssign {
                buf: binding.buf_expr.clone(),
                index: off,
                value: bval,
                unchecked: false,
                span,
            }
        }
        StructViewKind::I8 => Stmt::IndexAssign {
            buf: binding.buf_expr.clone(),
            index: off,
            value,
            unchecked: false,
            span,
        },
        StructViewKind::U8 => {
            let v_i32 = Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::Cast {
                    to: Ty::I32,
                    arg: Box::new(value),
                    mode: CastMode::Wrap,
                },
            );
            Stmt::IndexAssign {
                buf: binding.buf_expr.clone(),
                index: off,
                value: v_i32,
                unchecked: false,
                span,
            }
        }
        StructViewKind::U16 => {
            let v_i32 = Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::Cast {
                    to: Ty::I32,
                    arg: Box::new(value),
                    mode: CastMode::Wrap,
                },
            );
            Stmt::BinaryWrite {
                kind: BinaryKind::U16,
                buf: binding.buf_expr.clone(),
                offset: off,
                value: v_i32,
                unchecked: false,
                span,
            }
        }
        other => {
            let bk = other.binary_kind().expect("multi-byte kind");
            Stmt::BinaryWrite {
                kind: bk,
                buf: binding.buf_expr.clone(),
                offset: off,
                value,
                unchecked: false,
                span,
            }
        }
    }
}

impl Checker {
    pub(crate) fn lookup_struct_view_layout<'a>(
        &'a self,
        sym: SymId,
        ctx: &'a FnCtx,
    ) -> Option<&'a [StructViewLayoutEntry]> {
        ctx.lookup_struct_view_layout(sym)
            .or_else(|| self.global_struct_view_layouts.get(&sym).map(Vec::as_slice))
    }

    /// Match `const view(: StructView<Row>)? = openStructView<Row>(buf, LAYOUT)` or
    /// `openPackedStructView<Row>(buf, LAYOUT)` in local variable declarations.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn try_match_open_struct_view(
        &mut self,
        sym: SymId,
        var_name: &str,
        is_const: bool,
        type_ann: Option<&TSTypeAnnotation<'_>>,
        init_ast: &Expression<'_>,
        span: u32,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) -> bool {
        let Expression::CallExpression(c) = init_ast else {
            return false;
        };
        let Expression::Identifier(callee_id) = &c.callee else {
            return false;
        };
        let packed = match callee_id.name.as_str() {
            "openStructView" => false,
            "openPackedStructView" => true,
            _ => return false,
        };
        let fn_label = callee_id.name.as_str();

        if !is_const {
            self.diags.error(
                "IBX1087",
                span,
                format!("`{fn_label}` view `{var_name}` must be declared with `const`"),
                "Non-rebindable `const` StructView bindings preserve direct aliasing provenance onto the backing `Uint8Array`.",
                format!("Write `const {var_name} = {fn_label}<Row>(buf, LAYOUT);`."),
            );
        }

        // Optional `: StructView<Row>` type annotation on the variable declaration.
        let ann_sid: Option<StructId> = type_ann.and_then(|ta| {
            if let TSType::TSTypeReference(tr) = &ta.type_annotation
                && let TSTypeName::IdentifierReference(id) = &tr.type_name
                && id.name.as_str() == "StructView"
                && let Some(tp) = tr.type_arguments.as_ref().and_then(|a| a.params.first())
                && let Ty::Struct(s) = self.resolve_type(tp)
            {
                Some(s)
            } else {
                self.diags.error(
                    "IBX1003",
                    ta.span.start,
                    format!("Type annotation for `{fn_label}` must be `StructView<Row>`"),
                    "A struct view binding has type `StructView<Row>` matching its row type argument.",
                    "Use `: StructView<Row>` or omit the annotation.",
                );
                None
            }
        });

        let sid = c
            .type_arguments
            .as_ref()
            .and_then(|ta| ta.params.first())
            .and_then(|t| match self.resolve_type(t) {
                Ty::Struct(s) => Some(s),
                _ => None,
            })
            .or(ann_sid);
        let Some(sid) = sid else {
            self.diags.error(
                "IBX1086",
                span,
                format!("`{fn_label}<Row>(buf, LAYOUT)` requires a concrete flat `Value<Row>` type argument"),
                "Opening a `StructView<Row>` validates every field name, order, and storage kind against `Row`.",
                format!("Write `const {var_name} = {fn_label}<MyRow>(buf, MY_LAYOUT);`."),
            );
            return true;
        };
        if let Some(asid) = ann_sid
            && asid != sid
        {
            self.diags.error(
                "IBX1003",
                span,
                format!(
                    "Annotated `StructView<{}>` does not match `{fn_label}<{}>`",
                    self.types.struct_def(asid).name,
                    self.types.struct_def(sid).name
                ),
                "The declared annotation and call type argument must refer to the same row struct.",
                "Use matching row types on both sides.",
            );
            return true;
        }

        if c.arguments.len() != 2 {
            self.diags.error(
                "IBX1010",
                span,
                format!("`{fn_label}<Row>(buf, LAYOUT)` requires exactly 2 arguments (buffer and const layout descriptor)"),
                "The explicit layout descriptor fixes compact storage widths (`f32`/`u16`/`u8`/...) and guarantees exact Stock-Node parity (`LLP 0020.015 §2.2`).",
                format!("Pass both arguments: `{fn_label}<Row>(buf, LAYOUT)`."),
            );
            return true;
        }

        // Validate Row struct (`IBX1086`): concrete, non-empty, unbranded, unrefined, bit-complete scalars only!
        let sdef = self.types.struct_def(sid).clone();
        if sdef.is_skolem || sdef.fields.is_empty() {
            self.diags.error(
                "IBX1086",
                span,
                format!("`{}` cannot be used as a `StructView` row (must be a concrete non-empty flat struct)", sdef.name),
                "`StructView<Row>` requires a concrete non-empty flat scalar struct.",
                "Use a concrete non-empty `interface` / `Value<{ ... }>` struct.",
            );
            return true;
        }
        for fld in &sdef.fields {
            if fld.brand.is_some() || fld.range.is_some() {
                self.diags.error(
                    "IBX1086",
                    span,
                    format!(
                        "`StructView` row `{}` field `{}` cannot use `Brand` or `Ranged`",
                        sdef.name, fld.name
                    ),
                    "Headerless mutable raw-byte overlays admit only bit-complete unbranded/unrefined scalars so untrusted bytes cannot forge brands or cause hidden read traps (`LLP 0020.015 §2.2`).",
                    "Store plain `i32`/`u32`/`i64`/`u64`/`f64`/`boolean` in the view and validate or brand explicitly after reading.",
                );
                return true;
            }
            if !matches!(fld.ty, Ty::Bool | Ty::I32 | Ty::U32 | Ty::I64 | Ty::U64 | Ty::F64) {
                self.diags.error(
                    "IBX1086",
                    span,
                    format!(
                        "`StructView` row `{}` field `{}` has unsupported type `{}`",
                        sdef.name,
                        fld.name,
                        fld.ty.display(&self.types)
                    ),
                    "Admitted `StructView<Row>` field types are bit-complete scalars: `boolean`, `i32`, `u32`, `i64`, `u64`, `f64` (rejecting `i53`, nested structs, unions, arrays, and strings) (`LLP 0020.015 §2.2`).",
                    "Use plain bit-complete scalar fields in `Row`.",
                );
                return true;
            }
        }

        // Parse & validate required 2nd arg `LAYOUT`.
        let entries_opt = match c.arguments[1].as_expression() {
            Some(Expression::Identifier(lid)) => self
                .interner
                .get(lid.name.as_str())
                .and_then(|lsym| self.lookup_struct_view_layout(lsym, ctx).map(|s| s.to_vec())),
            Some(e) => try_parse_struct_view_layout_literal(e),
            None => None,
        };
        let Some(entries) = entries_opt else {
            self.diags.error(
                "IBX1086",
                c.arguments[1].span().start,
                format!("`{fn_label}` second argument must be a `const` `[[field, kind], ...] as const` layout descriptor"),
                "Valid storage kinds are `bool`, `i8`, `u8`, `i16`, `u16`, `i32`, `u32`, `f32`, `i64`, `u64`, `f64`.",
                "Declare `const LAYOUT = [[\"x\", \"f32\"], [\"y\", \"f32\"]] as const;` and pass it as the second argument.",
            );
            return true;
        };
        if entries.len() != sdef.fields.len() {
            self.diags.error(
                "IBX1086",
                span,
                format!(
                    "`{fn_label}<{}>` layout has {} field(s), but `{}` declares {} field(s)",
                    sdef.name,
                    entries.len(),
                    sdef.name,
                    sdef.fields.len()
                ),
                "Every field of `Row` must appear in exact declaration order.",
                "Update the layout descriptor to list every field of `Row` in order.",
            );
            return true;
        }
        let mut offset = 0u32;
        let mut max_align = 1u32;
        let mut field_layouts = Vec::with_capacity(sdef.fields.len());
        let mut covered: Vec<(u32, u32)> = Vec::with_capacity(sdef.fields.len());
        for (idx, (ent, fld)) in entries.iter().zip(sdef.fields.iter()).enumerate() {
            if ent.name != fld.name {
                self.diags.error(
                    "IBX1086",
                    ent.span,
                    format!(
                        "`{fn_label}<{}>` layout entry #{idx} field name `{}` does not match `{}`",
                        sdef.name, ent.name, fld.name
                    ),
                    "Layout entries must match `Row`'s fields in exact declaration order.",
                    format!("Use `\"{}\"` at index {idx}.", fld.name),
                );
                return true;
            }
            if ent.kind.expected_row_ty() != fld.ty {
                self.diags.error(
                    "IBX1086",
                    ent.span,
                    format!(
                        "`{fn_label}<{}>` field `{}` storage kind `\"{}\"` expects row field type `{}`, found `{}`",
                        sdef.name,
                        fld.name,
                        ent.kind_str,
                        ent.kind.expected_row_ty().display(&self.types),
                        fld.ty.display(&self.types)
                    ),
                    "Storage widths must match their Ibex TS field type (`f32`/`f64` -> `f64`; `i8`/`i16`/`i32` -> `i32`; `u8`/`u16`/`u32` -> `u32`; `i64` -> `i64`; `u64` -> `u64`; `bool` -> `boolean`).",
                    "Match the layout kind to the field type in `Row`.",
                );
                return true;
            }
            let align = if packed { 1 } else { ent.kind.c_align() };
            let width = ent.kind.byte_width();
            offset = align_up(offset, align);
            max_align = max_align.max(align);
            covered.push((offset, offset + width));
            field_layouts.push(StructViewFieldLayout {
                name: fld.name.clone(),
                sym: fld.sym,
                field_idx: idx,
                kind: ent.kind,
                ty: fld.ty,
                offset,
            });
            offset += width;
        }
        let stride = align_up(offset, if packed { 1 } else { max_align });
        if stride == 0 || stride > STRUCT_VIEW_MAX_STRIDE {
            self.diags.error(
                "IBX1086",
                span,
                format!("`StructView<{}>` stride ({stride} bytes) exceeds 65,536-byte limit", sdef.name),
                "Keeping row stride <= 64 KB guarantees `i32 * stride + off` cannot overflow `i53`.",
                "Split oversized rows into smaller structs.",
            );
            return true;
        }
        let mut padding_offsets = Vec::new();
        for b in 0..stride {
            if !covered.iter().any(|&(lo, hi)| b >= lo && b < hi) {
                padding_offsets.push(b);
            }
        }

        // Validate 1st arg `buf`: must be a direct Local/Global `Uint8Array` or `BytesView`.
        let buf_expr = self.check_arg(&c.arguments[0], None, ctx);
        if !matches!(buf_expr.ty, Ty::TypedArray(TaKind::U8) | Ty::BytesView | Ty::Error) {
            self.diags.error(
                "IBX1003",
                buf_expr.span,
                format!(
                    "`{fn_label}` expects `Uint8Array` or `BytesView`, found `{}`",
                    buf_expr.ty.display(&self.types)
                ),
                "`StructView<Row>` overlays caller-owned byte buffers (`In`/`InOut`/`Out<Uint8Array>`).",
                "Pass a `Uint8Array` or `BytesView` variable.",
            );
            return true;
        }
        if !matches!(buf_expr.kind, ExprKind::Local(_) | ExprKind::Global(_)) {
            self.diags.error(
                "IBX1087",
                buf_expr.span,
                format!("Bind the backing buffer to a variable before calling `{fn_label}`"),
                "Direct buffer bindings preserve zero-copy aliasing provenance without duplicating subview expressions.",
                "Write `const sub = raw.subarray(...); const view = openStructView<Row>(sub, LAYOUT);`.",
            );
            return true;
        }
        let buf_is_readonly = matches!(buf_expr.ty, Ty::BytesView)
            || self.is_readonly_buf(&buf_expr, ctx);

        // Emit runtime divisibility guard when `stride > 1`: `if ((buf.length % stride) !== 0) fail(3, ...);`.
        let len_get = Expr::unbranded(
            Ty::I32,
            span,
            ExprKind::LengthGet {
                buf: Box::new(buf_expr.clone()),
            },
        );
        if stride > 1 {
            let rem = Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::IntDiv {
                    op: IntDivOp::CheckedImod,
                    left: Box::new(len_get.clone()),
                    right: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(stride as i32))),
                    unchecked: true,
                },
            );
            let cond = Expr::unbranded(
                Ty::Bool,
                span,
                ExprKind::Bin {
                    op: BinOp::Neq,
                    left: Box::new(rem),
                    right: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(0))),
                },
            );
            out.push(Stmt::If {
                cond,
                then_body: vec![Stmt::Fail {
                    code: Expr::unbranded(Ty::I32, span, ExprKind::LitI32(3)),
                    msg: Some(STRUCT_VIEW_STRIDE_TRAP_MSG.to_owned()),
                    span,
                }],
                else_body: Vec::new(),
                then_braced: true,
                else_braced: false,
                span,
            });
        }

        // Bind immutable `len_local = idiv(buf.length, stride)` so Tier-1 Farkas proves `len_local * stride <= buf.length`.
        let len_name = format!("__sv_len_{var_name}_{}", ctx.locals.len());
        let len_sym = self.interner.intern(&len_name);
        let len_local = ctx.add_local(len_name, len_sym, Ty::I32, true, false);
        let len_init = if stride == 1 {
            len_get
        } else {
            Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::IntDiv {
                    op: IntDivOp::CheckedIdiv,
                    left: Box::new(len_get),
                    right: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::LitI32(stride as i32))),
                    unchecked: true,
                },
            )
        };
        out.push(Stmt::Let {
            local: len_local,
            init: len_init,
            span,
        });

        if let ExprKind::Local(blid) = buf_expr.kind {
            ctx.buf_used_non_len.insert(blid);
        }
        let binding = StructViewBinding {
            buf_expr,
            buf_is_readonly,
            len_local,
            layout: StructViewLayout {
                sid,
                stride,
                fields: field_layouts,
                padding_offsets,
            },
        };
        if let Some(scope) = ctx.struct_views.last_mut() {
            scope.insert(sym, binding);
        }
        true
    }

    /// Resolve `view.length`, `view.byteLength`, `view.stride`, or `view[i].field`.
    pub(crate) fn try_check_struct_view_member(
        &mut self,
        m: &StaticMemberExpression<'_>,
        ctx: &mut FnCtx,
    ) -> Option<Expr> {
        let span = m.span.start;
        let prop = m.property.name.as_str();

        // 1. `view.length` / `view.byteLength` / `view.stride`
        if let Expression::Identifier(id) = &m.object
            && let Some(sym) = self.interner.get(id.name.as_str())
            && let Some(binding) = ctx.lookup_struct_view(sym).cloned()
        {
            return Some(match prop {
                "length" => Expr::unbranded(Ty::I32, span, ExprKind::Local(binding.len_local)),
                "byteLength" => Expr::unbranded(
                    Ty::I32,
                    span,
                    ExprKind::LengthGet {
                        buf: Box::new(binding.buf_expr),
                    },
                ),
                "stride" => Expr::unbranded(
                    Ty::I32,
                    span,
                    ExprKind::LitI32(binding.layout.stride as i32),
                ),
                _ => {
                    self.diags.error(
                        "IBX1009",
                        span,
                        format!("`StructView` has no property `.{prop}`"),
                        "Supported `StructView` members are `.length`, `.byteLength`, `.stride`, `[i].field`, `.get(i)`, and `.set(i, row)`.",
                        "Use `.length`, `[i].field`, `.get(i)`, or `.set(i, row)`.",
                    );
                    err_expr(span)
                }
            });
        }

        // 2. `view[i].field`
        if let Expression::ComputedMemberExpression(cm) = &m.object
            && let Expression::Identifier(id) = &cm.object
            && let Some(sym) = self.interner.get(id.name.as_str())
            && let Some(binding) = ctx.lookup_struct_view(sym).cloned()
        {
            if let ExprKind::Local(blid) = binding.buf_expr.kind
                && ctx.arena_owned_bufs.contains(&blid)
            {
                self.diags.error(
                    "IBX1162",
                    span,
                    format!("`StructView` `{}` aliases a `BumpArena`-owned backing buffer", id.name),
                    "Accessing a `StructView` backed by an arena-owned buffer aliases carved arena slices (`LLP 0020.021 §3.3`).",
                    "Open the `StructView` on a slice returned by `arenaAlloc(...)` or a distinct buffer.",
                );
            }
            let idx = self.check_index_expr(&cm.expression, ctx);
            let fsym = self.interner.intern(prop);
            let Some(field) = binding.layout.fields.iter().find(|f| f.sym == fsym) else {
                self.diags.error(
                    "IBX1009",
                    span,
                    format!(
                        "StructView row `{}` has no field `{prop}`",
                        self.types.struct_def(binding.layout.sid).name
                    ),
                    "Field reads must match a declared field of the `StructView<Row>` schema.",
                    "Check the row struct field names.",
                );
                return Some(err_expr(span));
            };
            return Some(emit_sv_field_read(&binding, field, &idx, span));
        }

        None
    }

    /// Reject bare escaping `view[i]` with `IBX1087`.
    pub(crate) fn try_reject_bare_struct_view_index(
        &mut self,
        m: &ComputedMemberExpression<'_>,
        ctx: &FnCtx,
    ) -> Option<Expr> {
        if let Expression::Identifier(id) = &m.object
            && let Some(sym) = self.interner.get(id.name.as_str())
            && ctx.lookup_struct_view(sym).is_some()
        {
            let span = m.span.start;
            self.diags.error(
                "IBX1087",
                span,
                "Cannot materialize mutable `StructView` row `view[i]` as a standalone value",
                "Forbidding bare `view[i]` references prevents Proxy-aliasing divergence between Stock Node and compiled C11/Wasm/JS (`LLP 0020.015 §2.3`).",
                "Use `view.get(i)` to copy a row by value, or access a field directly (`view[i].field`).",
            );
            return Some(err_expr(span));
        }
        None
    }

    /// Lower `view.get(i)` expression -> by-value `StructLit`.
    pub(crate) fn try_check_struct_view_get_call(
        &mut self,
        c: &CallExpression<'_>,
        ctx: &mut FnCtx,
    ) -> Option<Expr> {
        let Expression::StaticMemberExpression(m) = &c.callee else {
            return None;
        };
        let Expression::Identifier(id) = &m.object else {
            return None;
        };
        let sym = self.interner.get(id.name.as_str())?;
        let binding = ctx.lookup_struct_view(sym)?.clone();
        let span = c.span.start;
        if let ExprKind::Local(blid) = binding.buf_expr.kind
            && ctx.arena_owned_bufs.contains(&blid)
        {
            self.diags.error(
                "IBX1162",
                span,
                format!("`StructView` `{}` aliases a `BumpArena`-owned backing buffer", id.name),
                "Accessing a `StructView` backed by an arena-owned buffer aliases carved arena slices (`LLP 0020.021 §3.3`).",
                "Open the `StructView` on a slice returned by `arenaAlloc(...)` or a distinct buffer.",
            );
        }
        let method = m.property.name.as_str();
        if method != "get" {
            self.diags.error(
                "IBX1009",
                span,
                format!("Unsupported `StructView` method `.{method}()` in expression position"),
                "Supported `StructView` methods are `.get(i)` (expression) and `.set(i, row)` (statement).",
                "Use `view.get(i)` or `view.set(i, row)`.",
            );
            return Some(err_expr(span));
        }
        if c.arguments.len() != 1 {
            self.diags.error(
                "IBX1010",
                span,
                "`StructView.get(i)` expects exactly 1 index argument",
                "Copies all fields of row `i` into a fresh `Value<Row>` struct.",
                "Call `view.get(i)`.",
            );
            return Some(err_expr(span));
        }
        let idx_ast = c.arguments[0].as_expression()?;
        let idx = self.check_index_expr(idx_ast, ctx);
        if binding.layout.fields.len() > 1
            && !matches!(
                idx.kind,
                ExprKind::Local(_) | ExprKind::LitI32(_) | ExprKind::LitU32(_) | ExprKind::LitI53(_)
            )
        {
            self.diags.error(
                "IBX1005",
                idx.span,
                "Bind the `view.get(i)` index expression to a local variable first",
                "Reading multiple fields from `view.get(expr)` would evaluate a complex index expression more than once.",
                "Write `const idx: i32 = ...; const row = view.get(idx);`.",
            );
            return Some(err_expr(span));
        }
        let fields = binding
            .layout
            .fields
            .iter()
            .map(|f| emit_sv_field_read(&binding, f, &idx, span))
            .collect();
        Some(Expr::unbranded(
            Ty::Struct(binding.layout.sid),
            span,
            ExprKind::StructLit {
                struct_id: binding.layout.sid,
                fields,
                eval_order: Vec::new(),
            },
        ))
    }

    /// Lower `view.set(i, row)` statement -> zero padding bytes + write all fields.
    pub(crate) fn try_check_struct_view_set_stmt(
        &mut self,
        c: &CallExpression<'_>,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) -> bool {
        let Expression::StaticMemberExpression(m) = &c.callee else {
            return false;
        };
        let Expression::Identifier(id) = &m.object else {
            return false;
        };
        let Some(sym) = self.interner.get(id.name.as_str()) else {
            return false;
        };
        let Some(binding) = ctx.lookup_struct_view(sym).cloned() else {
            return false;
        };
        if m.property.name.as_str() != "set" {
            return false;
        }
        let span = c.span.start;
        if let ExprKind::Local(blid) = binding.buf_expr.kind
            && ctx.arena_owned_bufs.contains(&blid)
        {
            self.diags.error(
                "IBX1162",
                span,
                format!("`StructView` `{}` aliases a `BumpArena`-owned backing buffer", id.name),
                "Writing through a `StructView` backed by an arena-owned buffer aliases carved arena slices (`LLP 0020.021 §3.3`).",
                "Open the `StructView` on a slice returned by `arenaAlloc(...)` or a distinct buffer.",
            );
            return true;
        }
        if binding.buf_is_readonly {
            self.diags.error(
                "IBX1031",
                span,
                format!("Cannot write to read-only `StructView` `{}`", id.name),
                "A `StructView` opened over `In<Uint8Array>`, `BytesView`, or a `readonly` buffer is strictly read-only (`LLP 0020.015 §2.3`).",
                "Pass `InOut<Uint8Array>` or `Out<Uint8Array>` to mutate rows.",
            );
            return true;
        }
        if c.arguments.len() != 2 {
            self.diags.error(
                "IBX1010",
                span,
                "`StructView.set(i, row)` expects exactly 2 arguments",
                "Writes all fields of `row` into row `i` and zeroes all inter-field/tail padding bytes.",
                "Call `view.set(i, row)`.",
            );
            return true;
        }
        let Some(idx_ast) = c.arguments[0].as_expression() else {
            return true;
        };
        let Some(row_ast) = c.arguments[1].as_expression() else {
            return true;
        };
        let idx_raw = self.check_index_expr(idx_ast, ctx);
        let idx = self.bind_sv_index_if_complex(idx_raw, ctx, out);
        let row_ty = Ty::Struct(binding.layout.sid);
        let row_raw = self.check_expr(row_ast, Some(row_ty), ctx);
        self.expect_type(row_ty, row_raw.ty, row_raw.span, "`StructView.set` row");
        let row = if matches!(row_raw.kind, ExprKind::Local(_)) {
            row_raw
        } else {
            let tmp_name = format!("__sv_row_{}", ctx.locals.len());
            let tmp_sym = self.interner.intern(&tmp_name);
            let tmp_lid = ctx.add_local(tmp_name, tmp_sym, row_ty, true, false);
            out.push(Stmt::Let {
                local: tmp_lid,
                init: row_raw,
                span,
            });
            Expr::unbranded(row_ty, span, ExprKind::Local(tmp_lid))
        };

        // Deterministically zero all inter-field and tail padding bytes before/alongside field writes!
        for &pad_off in &binding.layout.padding_offsets {
            let off = make_sv_byte_offset(&idx, binding.layout.stride, pad_off, span);
            out.push(Stmt::IndexAssign {
                buf: binding.buf_expr.clone(),
                index: off,
                value: Expr::unbranded(Ty::I32, span, ExprKind::LitI32(0)),
                unchecked: false,
                span,
            });
        }
        for f in &binding.layout.fields {
            let fval = Expr::unbranded(
                f.ty,
                span,
                ExprKind::FieldGet {
                    base: Box::new(row.clone()),
                    struct_id: binding.layout.sid,
                    field_idx: f.field_idx,
                },
            );
            out.push(emit_sv_field_write(&binding, f, &idx, fval, span));
        }
        true
    }

    /// Lower `view[i].field = val` or `view[i].field op= val`.
    pub(crate) fn try_check_struct_view_assign_stmt(
        &mut self,
        m: &StaticMemberExpression<'_>,
        compound_op: Option<BinOp>,
        rhs_ast: &Expression<'_>,
        span: u32,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) -> bool {
        let Expression::ComputedMemberExpression(cm) = &m.object else {
            return false;
        };
        let Expression::Identifier(id) = &cm.object else {
            return false;
        };
        let Some(sym) = self.interner.get(id.name.as_str()) else {
            return false;
        };
        let Some(binding) = ctx.lookup_struct_view(sym).cloned() else {
            return false;
        };
        if let ExprKind::Local(blid) = binding.buf_expr.kind
            && ctx.arena_owned_bufs.contains(&blid)
        {
            self.diags.error(
                "IBX1162",
                span,
                format!("`StructView` `{}` aliases a `BumpArena`-owned backing buffer", id.name),
                "Mutating a `StructView` backed by an arena-owned buffer aliases carved arena slices (`LLP 0020.021 §3.3`).",
                "Open the `StructView` on a slice returned by `arenaAlloc(...)` or a distinct buffer.",
            );
            return true;
        }
        if binding.buf_is_readonly {
            self.diags.error(
                "IBX1031",
                span,
                format!("Cannot mutate field `.{}` on read-only `StructView` `{}`", m.property.name, id.name),
                "A `StructView` opened over `In<Uint8Array>`, `BytesView`, or a `readonly` buffer is strictly read-only (`LLP 0020.015 §2.3`).",
                "Pass `InOut<Uint8Array>` or `Out<Uint8Array>` to mutate rows.",
            );
            return true;
        }
        let fsym = self.interner.intern(m.property.name.as_str());
        let Some(field) = binding.layout.fields.iter().find(|f| f.sym == fsym).cloned() else {
            self.diags.error(
                "IBX1009",
                span,
                format!(
                    "StructView row `{}` has no field `{}`",
                    self.types.struct_def(binding.layout.sid).name,
                    m.property.name
                ),
                "Field assignments must target a declared field of `Row`.",
                "Check the field name on the row struct.",
            );
            return true;
        };
        let idx_raw = self.check_index_expr(&cm.expression, ctx);
        let idx = self.bind_sv_index_if_complex(idx_raw, ctx, out);
        let rhs = self.check_expr(rhs_ast, Some(field.ty), ctx);
        let value = if let Some(op) = compound_op {
            self.expect_brand(
                None,
                self.infer_expr_brand(&rhs, ctx),
                field.ty,
                span,
                "StructView compound assignment",
            );
            let cur = emit_sv_field_read(&binding, &field, &idx, span);
            self.check_bin_op(op, cur, rhs, span, ctx.in_spec)
        } else {
            self.expect_type(field.ty, rhs.ty, span, "StructView field assignment");
            self.expect_brand(
                None,
                self.infer_expr_brand(&rhs, ctx),
                field.ty,
                span,
                "StructView field assignment",
            );
            rhs
        };
        out.push(emit_sv_field_write(&binding, &field, &idx, value, span));
        true
    }

    /// Lower `view[i].field++` / `view[i].field--`.
    pub(crate) fn try_check_struct_view_update_stmt(
        &mut self,
        u: &UpdateExpression<'_>,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) -> bool {
        let SimpleAssignmentTarget::StaticMemberExpression(m) = &u.argument else {
            return false;
        };
        let Expression::ComputedMemberExpression(cm) = &m.object else {
            return false;
        };
        let Expression::Identifier(id) = &cm.object else {
            return false;
        };
        let Some(sym) = self.interner.get(id.name.as_str()) else {
            return false;
        };
        let Some(binding) = ctx.lookup_struct_view(sym).cloned() else {
            return false;
        };
        let span = u.span.start;
        if binding.buf_is_readonly {
            self.diags.error(
                "IBX1031",
                span,
                format!("Cannot increment/decrement field `.{}` on read-only `StructView` `{}`", m.property.name, id.name),
                "Read-only `StructView` bindings cannot be mutated.",
                "Pass `InOut<Uint8Array>` to mutate rows.",
            );
            return true;
        }
        let fsym = self.interner.intern(m.property.name.as_str());
        let Some(field) = binding.layout.fields.iter().find(|f| f.sym == fsym).cloned() else {
            self.diags.error(
                "IBX1009",
                span,
                format!(
                    "StructView row `{}` has no field `{}`",
                    self.types.struct_def(binding.layout.sid).name,
                    m.property.name
                ),
                "Field updates must target a declared field of `Row`.",
                "Check the field name on the row struct.",
            );
            return true;
        };
        if !field.ty.is_numeric() {
            self.diags.error(
                "IBX1008",
                span,
                format!("Cannot apply `++`/`--` to non-numeric `StructView` field `{}`", field.name),
                "Increment/decrement requires a numeric scalar field.",
                "Use an explicit assignment.",
            );
            return true;
        }
        let idx_raw = self.check_index_expr(&cm.expression, ctx);
        let idx = self.bind_sv_index_if_complex(idx_raw, ctx, out);
        let cur = emit_sv_field_read(&binding, &field, &idx, span);
        let op = if u.operator == UpdateOperator::Increment {
            BinOp::Add
        } else {
            BinOp::Sub
        };
        let one = match field.ty {
            Ty::I32 => Expr::unbranded(Ty::I32, span, ExprKind::LitI32(1)),
            Ty::U32 => Expr::unbranded(Ty::U32, span, ExprKind::LitU32(1)),
            Ty::I64 => Expr::unbranded(Ty::I64, span, ExprKind::LitI64(1)),
            Ty::U64 => Expr::unbranded(Ty::U64, span, ExprKind::LitU64(1)),
            _ => Expr::unbranded(Ty::F64, span, ExprKind::LitF64(1.0)),
        };
        let next = self.check_bin_op(op, cur, one, span, ctx.in_spec);
        out.push(emit_sv_field_write(&binding, &field, &idx, next, span));
        true
    }

    fn bind_sv_index_if_complex(&mut self, idx: Expr, ctx: &mut FnCtx, out: &mut Vec<Stmt>) -> Expr {
        if matches!(
            idx.kind,
            ExprKind::Local(_) | ExprKind::LitI32(_) | ExprKind::LitU32(_) | ExprKind::LitI53(_)
        ) {
            return idx;
        }
        let span = idx.span;
        let ty = idx.ty;
        let name = format!("__sv_idx_{}", ctx.locals.len());
        let sym = self.interner.intern(&name);
        let lid = ctx.add_local(name, sym, ty, true, false);
        out.push(Stmt::Let {
            local: lid,
            init: idx,
            span,
        });
        Expr::unbranded(ty, span, ExprKind::Local(lid))
    }
}

fn match_buf_length_mod_eq(e: &Expr, want_eq: bool) -> Option<(BufRef, u32)> {
    let ExprKind::Bin { op, left, right } = &e.kind else {
        return None;
    };
    let expected_op = if want_eq { BinOp::Eq } else { BinOp::Neq };
    if *op != expected_op {
        return None;
    }
    let lhs = if matches!(right.kind, ExprKind::LitI32(0) | ExprKind::LitU32(0)) {
        left.as_ref()
    } else if matches!(left.kind, ExprKind::LitI32(0) | ExprKind::LitU32(0)) {
        right.as_ref()
    } else {
        return None;
    };
    let extract_buf = |b: &Expr| match b.kind {
        ExprKind::Local(l) => Some(BufRef::Local(l)),
        ExprKind::Global(g) => Some(BufRef::Global(g)),
        _ => None,
    };
    match &lhs.kind {
        ExprKind::IntDiv {
            op: IntDivOp::CheckedImod,
            left: ml,
            right: mr,
            ..
        }
        | ExprKind::Bin {
            op: BinOp::Mod,
            left: ml,
            right: mr,
        } => {
            let ExprKind::LengthGet { buf } = &ml.kind else {
                return None;
            };
            let d = match mr.kind {
                ExprKind::LitI32(k) if k > 1 => k as u32,
                ExprKind::LitU32(k) if k > 1 => k,
                _ => return None,
            };
            Some((extract_buf(buf)?, d))
        }
        ExprKind::Bin {
            op: BinOp::BitAnd,
            left: ml,
            right: mr,
        } => {
            let (len_e, mask_e) = if matches!(ml.kind, ExprKind::LengthGet { .. }) {
                (ml.as_ref(), mr.as_ref())
            } else {
                (mr.as_ref(), ml.as_ref())
            };
            let ExprKind::LengthGet { buf } = &len_e.kind else {
                return None;
            };
            let mask = match mask_e.kind {
                ExprKind::LitI32(m) if m > 0 => m as u32,
                ExprKind::LitU32(m) if m > 0 => m,
                _ => return None,
            };
            let k = mask.checked_add(1)?;
            if k.is_power_of_two() {
                Some((extract_buf(buf)?, k))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn collect_conjunct_divisors(e: &Expr, out: &mut std::collections::BTreeMap<BufRef, Vec<u32>>) {
    if let ExprKind::Bin {
        op: BinOp::And,
        left,
        right,
    } = &e.kind
    {
        collect_conjunct_divisors(left, out);
        collect_conjunct_divisors(right, out);
        return;
    }
    if let Some((bref, k)) = match_buf_length_mod_eq(e, true) {
        out.entry(bref).or_default().push(k);
    }
}

/// Collect buffer-length divisibility facts established by `requires(...)` or dominating
/// early-return guards (`if (buf.length % K !== 0) return;`) to discharge `openStructView` guards.
pub(crate) fn collect_buf_divisor_facts(stmts: &[Stmt]) -> std::collections::BTreeMap<BufRef, Vec<u32>> {
    let mut out: std::collections::BTreeMap<BufRef, Vec<u32>> = std::collections::BTreeMap::new();
    for s in stmts {
        match s {
            Stmt::Contract {
                kind: ContractKind::Requires,
                cond,
                ..
            } => collect_conjunct_divisors(cond, &mut out),
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } if else_body.is_empty()
                && then_body
                    .last()
                    .is_some_and(|st| matches!(st, Stmt::Return { .. })) =>
            {
                if let Some((bref, k)) = match_buf_length_mod_eq(cond, false) {
                    out.entry(bref).or_default().push(k);
                }
            }
            _ => {}
        }
    }
    out
}

pub(crate) fn is_proved_sv_stride_guard(
    cond: &Expr,
    then_body: &[Stmt],
    else_body: &[Stmt],
    divisors: &std::collections::BTreeMap<BufRef, Vec<u32>>,
) -> bool {
    if !else_body.is_empty() || then_body.len() != 1 {
        return false;
    }
    let Stmt::Fail { msg, .. } = &then_body[0] else {
        return false;
    };
    if msg.as_deref() != Some(STRUCT_VIEW_STRIDE_TRAP_MSG) {
        return false;
    }
    let Some((bref, stride)) = match_buf_length_mod_eq(cond, false) else {
        return false;
    };
    divisors
        .get(&bref)
        .is_some_and(|ks| ks.iter().any(|&k| k % stride == 0))
}
