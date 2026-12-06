//! C11 expression, binary-op, and math-intrinsic emitter for Ibex TS (`TypedIR -> C11`).
//!
//! @ref LLP 0017#2-codegen-enforced-efficiency-certification---certify — C11 expression lowering

use std::fmt::Write as _;

use crate::emit_c::{FnCEmitter, c_fn_symbol, c_type};
use crate::ir::*;
use crate::types::*;

impl<'a> FnCEmitter<'a> {
    pub(crate) fn emit_expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::LitF64(v) => {
                if v.is_nan() {
                    self.out.push_str("NAN");
                } else if v.is_infinite() {
                    if *v < 0.0 {
                        self.out.push_str("(-INFINITY)");
                    } else {
                        self.out.push_str("INFINITY");
                    }
                } else if *v == 0.0 && v.is_sign_negative() {
                    self.out.push_str("(-0.0)");
                } else {
                    let s = format!("{v:?}");
                    if s.contains('.') || s.contains('e') || s.contains('E') {
                        self.out.push_str(&s);
                    } else {
                        let _ = write!(self.out, "{s}.0");
                    }
                }
            }
            ExprKind::LitI32(v) => {
                if *v == i32::MIN {
                    self.out.push_str("(-2147483647 - 1)");
                } else {
                    let _ = write!(self.out, "{v}");
                }
            }
            ExprKind::LitU32(v) => {
                let _ = write!(self.out, "{v}u");
            }
            ExprKind::LitBool(b) => {
                self.out.push_str(if *b { "1u" } else { "0u" });
            }
            ExprKind::Local(l) => {
                let _ = write!(self.out, "l_{}", l.0);
            }
            ExprKind::Global(g) => {
                let _ = write!(self.out, "g_{}", self.module.globals[g.0 as usize].name);
            }
            ExprKind::Un { op, arg } => match op {
                UnOp::Neg => {
                    if arg.ty == Ty::I32 {
                        self.out.push_str("ibx_i32_neg(");
                        self.emit_expr(arg);
                        self.out.push(')');
                    } else if arg.ty == Ty::U32 {
                        self.out.push_str("(0u - (");
                        self.emit_expr(arg);
                        self.out.push_str("))");
                    } else {
                        self.out.push_str("(-(");
                        self.emit_expr(arg);
                        self.out.push_str("))");
                    }
                }
                UnOp::Not => {
                    self.out.push_str("(!(");
                    self.emit_expr(arg);
                    self.out.push_str("))");
                }
                UnOp::BitNot => {
                    self.out.push_str("(int32_t)(~(uint32_t)(");
                    self.emit_expr(arg);
                    self.out.push_str("))");
                }
            },
            ExprKind::Bin { op, left, right } => self.emit_bin(*op, left, right),
            ExprKind::IntDiv { op, left, right } => {
                let helper = match op {
                    IntDivOp::Idiv => "ibx_i32_div",
                    IntDivOp::Udiv => "ibx_u32_div",
                    IntDivOp::Imod => "ibx_i32_mod",
                    IntDivOp::Umod => "ibx_u32_mod",
                };
                let _ = write!(self.out, "{helper}(");
                self.emit_expr(left);
                self.out.push_str(", ");
                self.emit_expr(right);
                self.out.push(')');
            }
            ExprKind::Cast { to, arg } => match (*to, arg.ty) {
                (Ty::I32, Ty::F64) => {
                    self.out.push_str("ibx_f64_to_i32(");
                    self.emit_expr(arg);
                    self.out.push(')');
                }
                (Ty::U32, Ty::F64) => {
                    self.out.push_str("ibx_f64_to_u32(");
                    self.emit_expr(arg);
                    self.out.push(')');
                }
                (Ty::I32, _) => {
                    self.out.push_str("(int32_t)(");
                    self.emit_expr(arg);
                    self.out.push(')');
                }
                (Ty::U32, _) => {
                    self.out.push_str("(uint32_t)(");
                    self.emit_expr(arg);
                    self.out.push(')');
                }
                (Ty::F64, _) => {
                    self.out.push_str("(double)(");
                    self.emit_expr(arg);
                    self.out.push(')');
                }
                _ => self.emit_expr(arg),
            },
            ExprKind::Math { op, args } => self.emit_math(*op, args),
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                self.out.push('(');
                self.emit_expr(cond);
                self.out.push_str(" ? ");
                self.emit_expr(then_expr);
                self.out.push_str(" : ");
                self.emit_expr(else_expr);
                self.out.push(')');
            }
            ExprKind::Call { callee, args } => {
                let f = self.module.func(*callee);
                let sym = c_fn_symbol(f, &self.opts.symbol_prefix);
                let _ = write!(self.out, "{sym}(");
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.emit_expr(a);
                }
                self.out.push(')');
            }
            ExprKind::StructLit { struct_id, fields } => {
                let s = self.module.types.struct_def(*struct_id);
                let _ = write!(self.out, "(IbxS_{}){{ ", s.name);
                for (i, f) in fields.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    let _ = write!(self.out, ".f_{} = ", s.fields[i].name);
                    self.emit_expr(f);
                }
                self.out.push_str(" }");
            }
            ExprKind::UnionLit {
                union_id,
                arm_tag,
                struct_id,
                fields,
            } => {
                let u = self.module.types.union_def(*union_id);
                let arm_s = self.module.types.struct_def(*struct_id);
                let _ = write!(
                    self.out,
                    "(IbxU_{}){{ .kind = {arm_tag}, .u = {{ .arm_{arm_tag} = {{ ",
                    u.name
                );
                for (i, f) in fields.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    let _ = write!(self.out, ".f_{} = ", arm_s.fields[i].name);
                    self.emit_expr(f);
                }
                self.out.push_str(" } } }");
            }
            ExprKind::FieldGet {
                base,
                struct_id,
                field_idx,
            } => {
                let fname = &self.module.types.struct_def(*struct_id).fields[*field_idx].name;
                self.out.push('(');
                self.emit_expr(base);
                let _ = write!(self.out, ").f_{fname}");
            }
            ExprKind::UnionTag { base, .. } => {
                self.out.push('(');
                self.emit_expr(base);
                self.out.push_str(").kind");
            }
            ExprKind::UnionFieldGet {
                base,
                arm_tag,
                struct_id,
                field_idx,
                ..
            } => {
                let fname = &self.module.types.struct_def(*struct_id).fields[*field_idx].name;
                self.out.push('(');
                self.emit_expr(base);
                let _ = write!(self.out, ").u.arm_{arm_tag}.f_{fname}");
            }
            ExprKind::IndexGet {
                buf,
                index,
                unchecked,
            } => {
                let bref = match buf.kind {
                    ExprKind::Local(l) => Some(BufRef::Local(l)),
                    ExprKind::Global(g) => Some(BufRef::Global(g)),
                    _ => None,
                };
                let cast_prefix = match buf.ty {
                    Ty::TypedArray(TaKind::F32) => "(double)",
                    Ty::TypedArray(TaKind::I16 | TaKind::I8) => "(int32_t)",
                    Ty::TypedArray(TaKind::U16 | TaKind::U8) | Ty::BytesView | Ty::StrSlice => {
                        "(uint32_t)"
                    }
                    _ => "",
                };
                if *unchecked
                    && let Some(br) = bref
                    && let Some(pname) = self.lookup_ptr_alias(br).map(str::to_owned)
                {
                    let _ = write!(self.out, "{cast_prefix}{pname}[");
                    self.emit_expr(index);
                    self.out.push(']');
                    return;
                }
                // Safe GNU statement-expression checked read.
                self.out.push_str("({ ");
                let _ = write!(self.out, "{} _i = ", c_type(&self.module.types, index.ty));
                self.emit_expr(index);
                self.out.push_str("; ");
                if !*unchecked {
                    if index.ty == Ty::I32 {
                        self.out.push_str("if (_i < 0 || (uint32_t)_i >= (");
                    } else {
                        self.out.push_str("if (_i >= (");
                    }
                    self.emit_expr(buf);
                    self.out.push_str(").len) ibx_trap(\"index out of bounds\"); ");
                }
                let _ = write!(self.out, "{cast_prefix}(");
                self.emit_expr(buf);
                self.out.push_str(").ptr[(uint32_t)_i]; })");
            }
            ExprKind::LengthGet { buf } => {
                self.out.push('(');
                self.emit_expr(buf);
                self.out.push_str(").len");
            }
            ExprKind::SlabAtField {
                slab,
                struct_id,
                index,
                field_idx,
                unchecked,
            } => {
                let sdef = self.module.types.struct_def(*struct_id);
                let fdef = &sdef.fields[*field_idx];
                let stride = sdef.slab_stride.unwrap_or(8);
                let foff = fdef.slab_offset;
                if fdef.ty == Ty::StrSlice {
                    let bref = match slab.kind {
                        ExprKind::Local(l) => Some(BufRef::Local(l)),
                        ExprKind::Global(g) => Some(BufRef::Global(g)),
                        _ => None,
                    };
                    if *unchecked
                        && let Some(br) = bref
                        && let Some((rname, _, pname, plname)) = self.lookup_slab_alias(br)
                    {
                        let (rname, pname, plname) =
                            (rname.to_owned(), pname.to_owned(), plname.to_owned());
                        let _ = write!(self.out, "ibx_slab_read_str({rname} + (size_t)(");
                        self.emit_expr(index);
                        let _ = write!(self.out, ") * {stride}u + {foff}u, {pname}, {plname})");
                        return;
                    }
                    self.out.push_str("({ ");
                    let _ = write!(self.out, "{} _i = ", c_type(&self.module.types, index.ty));
                    self.emit_expr(index);
                    self.out.push_str("; IbxSlabView _s = ");
                    self.emit_expr(slab);
                    self.out.push_str("; ");
                    if !*unchecked {
                        if index.ty == Ty::I32 {
                            self.out.push_str(
                                "if (_i < 0 || (uint32_t)_i >= _s.len) ibx_trap(\"slab index out of bounds\"); ",
                            );
                        } else {
                            self.out.push_str(
                                "if (_i >= _s.len) ibx_trap(\"slab index out of bounds\"); ",
                            );
                        }
                    }
                    let _ = write!(
                        self.out,
                        "ibx_slab_read_str(_s.rows + (size_t)(uint32_t)_i * {stride}u + {foff}u, _s.pool, _s.pool_len); }})"
                    );
                    return;
                }
                let reader = match fdef.ty {
                    Ty::F64 => "ibx_slab_read_f64",
                    Ty::I32 => "ibx_slab_read_i32",
                    Ty::U32 => "ibx_slab_read_u32",
                    Ty::Bool => "ibx_slab_read_bool",
                    _ => "ibx_slab_read_u32",
                };
                let bref = match slab.kind {
                    ExprKind::Local(l) => Some(BufRef::Local(l)),
                    ExprKind::Global(g) => Some(BufRef::Global(g)),
                    _ => None,
                };
                if *unchecked
                    && let Some(br) = bref
                    && let Some((rname, _, _, _)) = self.lookup_slab_alias(br)
                {
                    let rname = rname.to_owned();
                    let _ = write!(self.out, "{reader}({rname} + (size_t)(");
                    self.emit_expr(index);
                    let _ = write!(self.out, ") * {stride}u + {foff}u)");
                    return;
                }
                self.out.push_str("({ ");
                let _ = write!(self.out, "{} _i = ", c_type(&self.module.types, index.ty));
                self.emit_expr(index);
                self.out.push_str("; IbxSlabView _s = ");
                self.emit_expr(slab);
                self.out.push_str("; ");
                if !*unchecked {
                    if index.ty == Ty::I32 {
                        self.out.push_str(
                            "if (_i < 0 || (uint32_t)_i >= _s.len) ibx_trap(\"slab index out of bounds\"); ",
                        );
                    } else {
                        self.out
                            .push_str("if (_i >= _s.len) ibx_trap(\"slab index out of bounds\"); ");
                    }
                }
                let _ = write!(
                    self.out,
                    "{reader}(_s.rows + (size_t)(uint32_t)_i * {stride}u + {foff}u); }})"
                );
            }
            ExprKind::SlabRowRev {
                slab,
                index,
                unchecked,
            } => {
                let bref = match slab.kind {
                    ExprKind::Local(l) => Some(BufRef::Local(l)),
                    ExprKind::Global(g) => Some(BufRef::Global(g)),
                    _ => None,
                };
                if *unchecked
                    && let Some(br) = bref
                    && let Some((_, dname, _, _)) = self.lookup_slab_alias(br)
                {
                    let dname = dname.to_owned();
                    let _ = write!(self.out, "ibx_slab_read_u32({dname} + (size_t)(");
                    self.emit_expr(index);
                    self.out.push_str(") * 24u + 8u)");
                    return;
                }
                self.out.push_str("({ ");
                let _ = write!(self.out, "{} _i = ", c_type(&self.module.types, index.ty));
                self.emit_expr(index);
                self.out.push_str("; IbxSlabView _s = ");
                self.emit_expr(slab);
                self.out.push_str("; ");
                if !*unchecked {
                    if index.ty == Ty::I32 {
                        self.out.push_str(
                            "if (_i < 0 || (uint32_t)_i >= _s.len) ibx_trap(\"slab index out of bounds\"); ",
                        );
                    } else {
                        self.out
                            .push_str("if (_i >= _s.len) ibx_trap(\"slab index out of bounds\"); ");
                    }
                }
                self.out
                    .push_str("ibx_slab_read_u32(_s.dir + (size_t)(uint32_t)_i * 24u + 8u); })");
            }
            ExprKind::OpenSlab { struct_id, bytes } => {
                let stride = self.module.types.struct_def(*struct_id).slab_stride.unwrap_or(8);
                self.out.push_str("ibx_slab_open((");
                self.emit_expr(bytes);
                self.out.push_str(").ptr, (");
                self.emit_expr(bytes);
                let _ = write!(self.out, ").len, {stride}u)");
            }
            ExprKind::NewTypedArray { kind, len } => {
                let ctor = match kind {
                    TaKind::F64 => "ibx_new_f64_arr",
                    TaKind::F32 => "ibx_new_f32_arr",
                    TaKind::I32 => "ibx_new_i32_arr",
                    TaKind::U32 => "ibx_new_u32_arr",
                    TaKind::I16 => "ibx_new_i16_arr",
                    TaKind::U16 => "ibx_new_u16_arr",
                    TaKind::I8 => "ibx_new_i8_arr",
                    TaKind::U8 => "ibx_new_u8_arr",
                };
                let _ = write!(self.out, "{ctor}((int32_t)(");
                self.emit_expr(len);
                self.out.push_str("))");
            }
            ExprKind::NewValueArray {
                elem,
                initial_cap,
            } => {
                match elem {
                    ValueElem::Struct(sid) => {
                        let sname = &self.module.types.struct_def(*sid).name;
                        let _ = write!(self.out, "ibx_new_va_{sname}((int32_t)(");
                    }
                    ValueElem::Union(uid) => {
                        let uname = &self.module.types.union_def(*uid).name;
                        let _ = write!(self.out, "ibx_new_va_u_{uname}((int32_t)(");
                    }
                }
                self.emit_expr(initial_cap);
                self.out.push_str("))");
            }
            ExprKind::ValueArrayPush { arr, value } => {
                if let Ty::ValueArray(elem) = arr.ty {
                    match elem {
                        ValueElem::Struct(sid) => {
                            let sname = &self.module.types.struct_def(sid).name;
                            let _ = write!(self.out, "ibx_push_va_{sname}(&(");
                        }
                        ValueElem::Union(uid) => {
                            let uname = &self.module.types.union_def(uid).name;
                            let _ = write!(self.out, "ibx_push_va_u_{uname}(&(");
                        }
                    }
                    self.emit_expr(arr);
                    self.out.push_str("), ");
                    self.emit_expr(value);
                    self.out.push(')');
                }
            }
            ExprKind::BytesLit(bytes) => {
                self.out.push_str("((IbxBytesView){ (const uint8_t *)");
                write_c_byte_string(bytes, self.out);
                let _ = write!(self.out, ", {}u }})", bytes.len());
            }
            ExprKind::StrSlice { base, start, end } => {
                self.out.push_str("ibx_str_slice((const uint8_t *)(");
                self.emit_expr(base);
                self.out.push_str(").ptr, (");
                self.emit_expr(base);
                self.out.push_str(").len, ");
                self.emit_i64_offset(start);
                self.out.push_str(", ");
                self.emit_i64_offset(end);
                self.out.push(')');
            }
            ExprKind::StrOp { op, args } => {
                let helper = match op {
                    StrOp::Eq => "ibx_str_eq",
                    StrOp::StartsWith => "ibx_str_starts_with",
                    StrOp::Contains => "ibx_str_contains",
                    StrOp::ContainsAsciiFold => "ibx_str_contains_fold",
                    StrOp::Compare => "ibx_str_compare",
                    StrOp::Hash32 => "ibx_str_hash32",
                };
                let _ = write!(self.out, "{helper}(");
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.emit_as_bytes_view(a);
                }
                self.out.push(')');
            }
            ExprKind::BinaryRead { kind, buf, offset } => {
                let helper = kind.c_read_helper();
                let _ = write!(self.out, "{helper}((const uint8_t *)(");
                self.emit_expr(buf);
                self.out.push_str(").ptr, (");
                self.emit_expr(buf);
                self.out.push_str(").len, ");
                self.emit_i64_offset(offset);
                self.out.push(')');
            }
            ExprKind::ConstTable(data) => {
                let kind = data.ta_kind();
                let len = match data {
                    ConstTableData::F64(v) => v.len(),
                    ConstTableData::F32(v) => v.len(),
                    ConstTableData::I32(v) => v.len(),
                    ConstTableData::U32(v) => v.len(),
                    ConstTableData::U8(v) => v.len(),
                };
                let _ = write!(
                    self.out,
                    "(({}){{ ({}[]){{ ",
                    kind.c_arr_type(),
                    kind.c_elem()
                );
                write_const_table_elems(data, self.out);
                let _ = write!(self.out, " }}, {len}u }})");
            }
            ExprKind::FnRef(_) | ExprKind::CallParam { .. } => {
                self.out.push('0');
            }
        }
    }

    fn emit_i64_offset(&mut self, e: &Expr) {
        if e.ty == Ty::U32 {
            self.out.push_str("(int64_t)(uint32_t)(");
            self.emit_expr(e);
            self.out.push(')');
        } else {
            self.out.push_str("(int64_t)(");
            self.emit_expr(e);
            self.out.push(')');
        }
    }

    fn emit_as_bytes_view(&mut self, e: &Expr) {
        if matches!(e.ty, Ty::BytesView | Ty::StrSlice) {
            self.emit_expr(e);
        } else {
            self.out.push_str("((IbxBytesView){ (const uint8_t *)(");
            self.emit_expr(e);
            self.out.push_str(").ptr, (");
            self.emit_expr(e);
            self.out.push_str(").len })");
        }
    }

    fn emit_bin(&mut self, op: BinOp, left: &Expr, right: &Expr) {
        if left.ty == Ty::I32 {
            match op {
                BinOp::Add => {
                    self.out.push_str("ibx_i32_add(");
                    self.emit_expr(left);
                    self.out.push_str(", ");
                    self.emit_expr(right);
                    self.out.push(')');
                    return;
                }
                BinOp::Sub => {
                    self.out.push_str("ibx_i32_sub(");
                    self.emit_expr(left);
                    self.out.push_str(", ");
                    self.emit_expr(right);
                    self.out.push(')');
                    return;
                }
                BinOp::Mul => {
                    self.out.push_str("ibx_i32_mul(");
                    self.emit_expr(left);
                    self.out.push_str(", ");
                    self.emit_expr(right);
                    self.out.push(')');
                    return;
                }
                BinOp::Shl => {
                    self.out.push_str("ibx_i32_shl(");
                    self.emit_expr(left);
                    self.out.push_str(", ");
                    self.emit_expr(right);
                    self.out.push(')');
                    return;
                }
                BinOp::Shr => {
                    self.out.push_str("ibx_i32_shr(");
                    self.emit_expr(left);
                    self.out.push_str(", ");
                    self.emit_expr(right);
                    self.out.push(')');
                    return;
                }
                BinOp::UShr => {
                    self.out.push_str("ibx_u32_shr((uint32_t)(");
                    self.emit_expr(left);
                    self.out.push_str("), (uint32_t)(");
                    self.emit_expr(right);
                    self.out.push_str("))");
                    return;
                }
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                    let sym = match op {
                        BinOp::BitAnd => "&",
                        BinOp::BitOr => "|",
                        _ => "^",
                    };
                    self.out.push_str("(int32_t)((uint32_t)(");
                    self.emit_expr(left);
                    let _ = write!(self.out, ") {sym} (uint32_t)(");
                    self.emit_expr(right);
                    self.out.push_str("))");
                    return;
                }
                _ => {}
            }
        }
        if left.ty == Ty::U32 {
            match op {
                BinOp::Shl => {
                    self.out.push_str("((");
                    self.emit_expr(left);
                    self.out.push_str(") << ((");
                    self.emit_expr(right);
                    self.out.push_str(") & 31u))");
                    return;
                }
                BinOp::Shr => {
                    self.out.push_str("ibx_i32_shr((int32_t)(");
                    self.emit_expr(left);
                    self.out.push_str("), (int32_t)(");
                    self.emit_expr(right);
                    self.out.push_str("))");
                    return;
                }
                BinOp::UShr => {
                    self.out.push_str("ibx_u32_shr(");
                    self.emit_expr(left);
                    self.out.push_str(", (uint32_t)(");
                    self.emit_expr(right);
                    self.out.push_str("))");
                    return;
                }
                _ => {}
            }
        }
        if left.ty == Ty::F64 && op == BinOp::Mod {
            self.out.push_str("fmod(");
            self.emit_expr(left);
            self.out.push_str(", ");
            self.emit_expr(right);
            self.out.push(')');
            return;
        }
        let sym = match op {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Mod => "%",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::UShr => ">>",
            BinOp::Eq => "==",
            BinOp::Neq => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "&&",
            BinOp::Or => "||",
        };
        self.out.push('(');
        self.emit_expr(left);
        let _ = write!(self.out, " {sym} ");
        self.emit_expr(right);
        self.out.push(')');
    }

    fn emit_math(&mut self, op: MathOp, args: &[Expr]) {
        match op {
            MathOp::Sqrt => {
                self.out.push_str("sqrt(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Abs => {
                self.out.push_str("fabs(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Floor => {
                self.out.push_str("floor(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Ceil => {
                self.out.push_str("ceil(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Trunc => {
                self.out.push_str("trunc(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Min => {
                self.out.push_str("ibx_f64_min(");
                self.emit_expr(&args[0]);
                self.out.push_str(", ");
                self.emit_expr(&args[1]);
                self.out.push(')');
            }
            MathOp::Max => {
                self.out.push_str("ibx_f64_max(");
                self.emit_expr(&args[0]);
                self.out.push_str(", ");
                self.emit_expr(&args[1]);
                self.out.push(')');
            }
            MathOp::Imul => {
                self.out.push_str("ibx_i32_mul((int32_t)(");
                self.emit_expr(&args[0]);
                self.out.push_str("), (int32_t)(");
                self.emit_expr(&args[1]);
                self.out.push_str("))");
            }
            MathOp::Clz32 => {
                self.out.push_str("ibx_clz32((uint32_t)(");
                self.emit_expr(&args[0]);
                self.out.push_str("))");
            }
            MathOp::Fround => {
                self.out.push_str("(double)(float)(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Sin => {
                self.out.push_str("sin(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Cos => {
                self.out.push_str("cos(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Tan => {
                self.out.push_str("tan(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Exp => {
                self.out.push_str("exp(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Log => {
                self.out.push_str("log(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Pow => {
                self.out.push_str("pow(");
                self.emit_expr(&args[0]);
                self.out.push_str(", ");
                self.emit_expr(&args[1]);
                self.out.push(')');
            }
        }
    }
}

pub(crate) fn write_c_byte_string(bytes: &[u8], out: &mut String) {
    out.push('"');
    for &b in bytes {
        let _ = write!(out, "\\x{b:02x}");
    }
    out.push('"');
}

pub(crate) fn write_const_table_elems(data: &ConstTableData, out: &mut String) {
    match data {
        ConstTableData::F64(vals) => {
            if vals.is_empty() {
                out.push_str("0.0");
                return;
            }
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                if v.is_nan() {
                    out.push_str("NAN");
                } else if v.is_infinite() {
                    out.push_str(if *v < 0.0 { "(-INFINITY)" } else { "INFINITY" });
                } else {
                    let s = format!("{v:?}");
                    if s.contains('.') || s.contains('e') || s.contains('E') {
                        out.push_str(&s);
                    } else {
                        let _ = write!(out, "{s}.0");
                    }
                }
            }
        }
        ConstTableData::F32(vals) => {
            if vals.is_empty() {
                out.push_str("0.0f");
                return;
            }
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let d = *v as f64;
                if d.is_nan() {
                    out.push_str("NAN");
                } else if d.is_infinite() {
                    out.push_str(if d < 0.0 { "(-INFINITY)" } else { "INFINITY" });
                } else {
                    let s = format!("{d:?}");
                    if s.contains('.') || s.contains('e') || s.contains('E') {
                        let _ = write!(out, "(float){s}");
                    } else {
                        let _ = write!(out, "(float){s}.0");
                    }
                }
            }
        }
        ConstTableData::I32(vals) => {
            if vals.is_empty() {
                out.push('0');
                return;
            }
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                if *v == i32::MIN {
                    out.push_str("(-2147483647 - 1)");
                } else {
                    let _ = write!(out, "{v}");
                }
            }
        }
        ConstTableData::U32(vals) => {
            if vals.is_empty() {
                out.push_str("0u");
                return;
            }
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{v}u");
            }
        }
        ConstTableData::U8(vals) => {
            if vals.is_empty() {
                out.push_str("0u");
                return;
            }
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{v}u");
            }
        }
    }
}
