//! Bounded deterministic `TypedIR` interpreter for `comptime*Table` builders (`LLP 0020.019 §3.1C`).
//!
//! @ref LLP 0020.019#31-pillar-1--sealed-rom-consttables-call-site-forall-discharge--fenced-comptime

use crate::comptime_eval::{MAX_COMPTIME_TABLE_BYTES, ta_elem_bytes};
use crate::ir::*;
use crate::types::{FnId, TaKind, Ty};

const MAX_COMPTIME_STEPS: u64 = 2_000_000;
const MAX_COMPTIME_CALL_DEPTH: usize = 64;
const I53_MIN: i64 = -9_007_199_254_740_991;
const I53_MAX: i64 = 9_007_199_254_740_991;

// ---------------------------------------------------------------------------
// Bounded deterministic `TypedIR` evaluator
// ---------------------------------------------------------------------------

pub(crate) struct EvalErr {
    pub(crate) span: u32,
    pub(crate) msg: String,
}

#[derive(Clone)]
enum BufBacking {
    U8(Vec<u8>),
    I8(Vec<i8>),
    U16(Vec<u16>),
    I16(Vec<i16>),
    I32(Vec<i32>),
    U32(Vec<u32>),
    I64(Vec<i64>),
    U64(Vec<u64>),
    F32(Vec<f32>),
    F64(Vec<f64>),
}

impl BufBacking {
    fn new_zero(kind: TaKind, len: usize) -> Self {
        match kind {
            TaKind::U8 => Self::U8(vec![0; len]),
            TaKind::I8 => Self::I8(vec![0; len]),
            TaKind::U16 => Self::U16(vec![0; len]),
            TaKind::I16 => Self::I16(vec![0; len]),
            TaKind::I32 => Self::I32(vec![0; len]),
            TaKind::U32 => Self::U32(vec![0; len]),
            TaKind::I64 => Self::I64(vec![0; len]),
            TaKind::U64 => Self::U64(vec![0; len]),
            TaKind::F32 => Self::F32(vec![0.0; len]),
            TaKind::F64 => Self::F64(vec![0.0; len]),
        }
    }

    fn from_const_table(data: &ConstTableData) -> Self {
        match data {
            ConstTableData::U8(v) => Self::U8(v.clone()),
            ConstTableData::I32(v) => Self::I32(v.clone()),
            ConstTableData::U32(v) => Self::U32(v.clone()),
            ConstTableData::F32(v) => Self::F32(v.clone()),
            ConstTableData::F64(v) => Self::F64(v.clone()),
        }
    }

    fn len(&self) -> usize {
        match self {
            Self::U8(v) => v.len(),
            Self::I8(v) => v.len(),
            Self::U16(v) => v.len(),
            Self::I16(v) => v.len(),
            Self::I32(v) => v.len(),
            Self::U32(v) => v.len(),
            Self::I64(v) => v.len(),
            Self::U64(v) => v.len(),
            Self::F32(v) => v.len(),
            Self::F64(v) => v.len(),
        }
    }

    fn get(&self, idx: usize) -> Val {
        match self {
            Self::U8(v) => Val::I32(v[idx] as i32),
            Self::I8(v) => Val::I32(v[idx] as i32),
            Self::U16(v) => Val::I32(v[idx] as i32),
            Self::I16(v) => Val::I32(v[idx] as i32),
            Self::I32(v) => Val::I32(v[idx]),
            Self::U32(v) => Val::U32(v[idx]),
            Self::I64(v) => Val::I64(v[idx]),
            Self::U64(v) => Val::U64(v[idx]),
            Self::F32(v) => Val::F64(canon_f64(v[idx] as f64)),
            Self::F64(v) => Val::F64(canon_f64(v[idx])),
        }
    }

    fn set(&mut self, idx: usize, val: &Val) {
        match self {
            Self::U8(v) => v[idx] = val.as_i64_wrap() as u8,
            Self::I8(v) => v[idx] = val.as_i64_wrap() as i8,
            Self::U16(v) => v[idx] = val.as_i64_wrap() as u16,
            Self::I16(v) => v[idx] = val.as_i64_wrap() as i16,
            Self::I32(v) => v[idx] = val.as_i64_wrap() as i32,
            Self::U32(v) => v[idx] = val.as_u64_wrap() as u32,
            Self::I64(v) => v[idx] = val.as_i64_wrap(),
            Self::U64(v) => v[idx] = val.as_u64_wrap(),
            Self::F32(v) => v[idx] = val.as_f64() as f32,
            Self::F64(v) => v[idx] = canon_f64(val.as_f64()),
        }
    }

    fn into_const_table(self, kind: TaKind) -> ConstTableData {
        match (kind, self) {
            (TaKind::U8, Self::U8(v)) => ConstTableData::U8(v),
            (TaKind::I32, Self::I32(v)) => ConstTableData::I32(v),
            (TaKind::U32, Self::U32(v)) => ConstTableData::U32(v),
            (TaKind::F32, Self::F32(v)) => ConstTableData::F32(v),
            (TaKind::F64, Self::F64(v)) => ConstTableData::F64(v),
            _ => unreachable!("output buffer kind matches comptime table kind"),
        }
    }
}

#[derive(Clone)]
enum Val {
    Void,
    Bool(bool),
    I32(i32),
    U32(u32),
    I53(i64),
    I64(i64),
    U64(u64),
    F64(f64),
    Buf { id: usize, start: usize, len: usize, readonly: bool },
    Struct(Vec<Val>),
    Union(i32, Vec<Val>),
    FixedArray(Vec<Val>),
}

impl Val {
    fn as_bool(&self, span: u32) -> Result<bool, EvalErr> {
        match *self {
            Self::Bool(b) => Ok(b),
            _ => Err(EvalErr { span, msg: "expected boolean value".into() }),
        }
    }

    fn as_i128(&self, span: u32) -> Result<i128, EvalErr> {
        match *self {
            Self::I32(v) => Ok(v as i128),
            Self::U32(v) => Ok(v as i128),
            Self::I53(v) => Ok(v as i128),
            Self::I64(v) => Ok(v as i128),
            Self::U64(v) => Ok(v as i128),
            _ => Err(EvalErr { span, msg: "expected integer value".into() }),
        }
    }

    fn as_i64_wrap(&self) -> i64 {
        match *self {
            Self::I32(v) => v as i64,
            Self::U32(v) => v as i64,
            Self::I53(v) | Self::I64(v) => v,
            Self::U64(v) => v as i64,
            Self::F64(v) => v as i64,
            Self::Bool(b) => i64::from(b),
            _ => 0,
        }
    }

    fn as_u64_wrap(&self) -> u64 {
        match *self {
            Self::I32(v) => v as i64 as u64,
            Self::U32(v) => v as u64,
            Self::I53(v) | Self::I64(v) => v as u64,
            Self::U64(v) => v,
            Self::F64(v) => v as u64,
            Self::Bool(b) => u64::from(b),
            _ => 0,
        }
    }

    fn as_f64(&self) -> f64 {
        match *self {
            Self::F64(v) => v,
            Self::I32(v) => v as f64,
            Self::U32(v) => v as f64,
            Self::I53(v) | Self::I64(v) => v as f64,
            Self::U64(v) => v as f64,
            Self::Bool(true) => 1.0,
            Self::Bool(false) => 0.0,
            _ => 0.0,
        }
    }
}

fn canon_f64(v: f64) -> f64 {
    if v.is_nan() {
        f64::from_bits(0x7ff8_0000_0000_0000)
    } else {
        v
    }
}

fn js_to_i32_from_f64(v: f64) -> i32 {
    if !v.is_finite() || v == 0.0 {
        return 0;
    }
    let t = v.trunc().rem_euclid(4_294_967_296.0);
    let u = t as u32;
    u as i32
}

enum Flow {
    Next,
    Break,
    Continue,
    Return(Val),
}

struct EvalEnv<'a> {
    module: &'a Module,
    bufs: Vec<BufBacking>,
    globals: Vec<Option<Val>>,
    steps: u64,
    depth: usize,
}

impl<'a> EvalEnv<'a> {
    fn tick(&mut self, span: u32) -> Result<(), EvalErr> {
        self.steps += 1;
        if self.steps > MAX_COMPTIME_STEPS {
            return Err(EvalErr {
                span,
                msg: format!("exceeded comptime fuel limit ({MAX_COMPTIME_STEPS} steps)"),
            });
        }
        Ok(())
    }

    fn alloc_buf(&mut self, backing: BufBacking, readonly: bool) -> Val {
        let len = backing.len();
        let id = self.bufs.len();
        self.bufs.push(backing);
        Val::Buf {
            id,
            start: 0,
            len,
            readonly,
        }
    }

    fn eval_call(&mut self, fid: FnId, args: Vec<Val>, span: u32) -> Result<Val, EvalErr> {
        self.tick(span)?;
        if self.depth >= MAX_COMPTIME_CALL_DEPTH {
            return Err(EvalErr {
                span,
                msg: format!("exceeded comptime call depth ({MAX_COMPTIME_CALL_DEPTH})"),
            });
        }
        let func = &self.module.functions[fid.0 as usize];
        let mut locals = vec![Val::Void; func.locals.len()];
        for (&pid, val) in func.params.iter().zip(args) {
            locals[pid.0 as usize] = val;
        }
        self.depth += 1;
        let res = self.eval_stmts(&func.body, &mut locals);
        self.depth -= 1;
        match res? {
            Flow::Return(v) => Ok(v),
            _ => Ok(Val::Void),
        }
    }

    fn eval_stmts(&mut self, stmts: &[Stmt], locals: &mut [Val]) -> Result<Flow, EvalErr> {
        for s in stmts {
            match self.eval_stmt(s, locals)? {
                Flow::Next => {}
                other => return Ok(other),
            }
        }
        Ok(Flow::Next)
    }

    fn eval_stmt(&mut self, s: &Stmt, locals: &mut [Val]) -> Result<Flow, EvalErr> {
        match s {
            Stmt::Let { local, init, span } => {
                self.tick(*span)?;
                let v = self.eval_expr(init, locals)?;
                locals[local.0 as usize] = v;
                Ok(Flow::Next)
            }
            Stmt::Assign { local, value, span } => {
                self.tick(*span)?;
                let v = self.eval_expr(value, locals)?;
                locals[local.0 as usize] = v;
                Ok(Flow::Next)
            }
            Stmt::IndexAssign { buf, index, value, span, .. } => {
                self.tick(*span)?;
                let bv = self.eval_expr(buf, locals)?;
                let iv = self.eval_expr(index, locals)?.as_i128(*span)?;
                let vv = self.eval_expr(value, locals)?;
                let Val::Buf { id, start, len, readonly } = bv else {
                    return Err(EvalErr { span: *span, msg: "expected TypedArray buffer".into() });
                };
                if readonly {
                    return Err(EvalErr { span: *span, msg: "cannot write to readonly buffer".into() });
                }
                if iv < 0 || (iv as usize) >= len {
                    return Err(EvalErr {
                        span: *span,
                        msg: format!("buffer write index {iv} out of bounds (length {len})"),
                    });
                }
                self.bufs[id].set(start + iv as usize, &vv);
                Ok(Flow::Next)
            }
            Stmt::If { cond, then_body, else_body, span, .. } => {
                self.tick(*span)?;
                if self.eval_expr(cond, locals)?.as_bool(*span)? {
                    self.eval_stmts(then_body, locals)
                } else {
                    self.eval_stmts(else_body, locals)
                }
            }
            Stmt::While { cond, body, span, .. } => loop {
                self.tick(*span)?;
                if !self.eval_expr(cond, locals)?.as_bool(*span)? {
                    return Ok(Flow::Next);
                }
                match self.eval_stmts(body, locals)? {
                    Flow::Next | Flow::Continue => {}
                    Flow::Break => return Ok(Flow::Next),
                    Flow::Return(v) => return Ok(Flow::Return(v)),
                }
            },
            Stmt::ForCounted(cf) => {
                let mut cur = self.eval_expr(&cf.init, locals)?.as_i128(cf.span)?;
                let lim = self.eval_expr(&cf.limit, locals)?.as_i128(cf.span)?;
                loop {
                    self.tick(cf.span)?;
                    let keep = if cf.step >= 0 {
                        if cf.inclusive { cur <= lim } else { cur < lim }
                    } else if cf.inclusive {
                        cur >= lim
                    } else {
                        cur > lim
                    };
                    if !keep {
                        return Ok(Flow::Next);
                    }
                    locals[cf.iv.0 as usize] = int_val_for_ty(cf.iv_ty, cur, cf.span)?;
                    match self.eval_stmts(&cf.body, locals)? {
                        Flow::Next | Flow::Continue => {}
                        Flow::Break => return Ok(Flow::Next),
                        Flow::Return(v) => return Ok(Flow::Return(v)),
                    }
                    cur = cur.checked_add(cf.step as i128).ok_or_else(|| EvalErr {
                        span: cf.span,
                        msg: "loop counter overflow".into(),
                    })?;
                }
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, span, .. } => {
                self.tick(*span)?;
                let sv = self.eval_expr(scrutinee, locals)?.as_i128(*span)?;
                for (tag, body) in arms {
                    if *tag as i128 == sv {
                        return match self.eval_stmts(body, locals)? {
                            Flow::Break => Ok(Flow::Next),
                            other => Ok(other),
                        };
                    }
                }
                match self.eval_stmts(default_body, locals)? {
                    Flow::Break => Ok(Flow::Next),
                    other => Ok(other),
                }
            }
            Stmt::SwitchUnion { scrutinee, arms, default_body, span, .. } => {
                self.tick(*span)?;
                let Val::Union(tag, _) = &locals[scrutinee.0 as usize] else {
                    return Err(EvalErr { span: *span, msg: "expected union scrutinee".into() });
                };
                let t = *tag;
                for a in arms {
                    if a.tag == t {
                        return match self.eval_stmts(&a.body, locals)? {
                            Flow::Break => Ok(Flow::Next),
                            other => Ok(other),
                        };
                    }
                }
                match self.eval_stmts(default_body, locals)? {
                    Flow::Break => Ok(Flow::Next),
                    other => Ok(other),
                }
            }
            Stmt::Return { value, span } => {
                self.tick(*span)?;
                let v = match value {
                    Some(e) => self.eval_expr(e, locals)?,
                    None => Val::Void,
                };
                Ok(Flow::Return(v))
            }
            Stmt::Break { .. } => Ok(Flow::Break),
            Stmt::Continue { .. } => Ok(Flow::Continue),
            Stmt::ExprStmt { expr, span } => {
                self.tick(*span)?;
                let _ = self.eval_expr(expr, locals)?;
                Ok(Flow::Next)
            }
            Stmt::Contract { kind, cond, span, label } => {
                if matches!(kind, ContractKind::Requires | ContractKind::Assert) {
                    self.tick(*span)?;
                    if !self.eval_expr(cond, locals)?.as_bool(*span)? {
                        let lbl = label.as_deref().unwrap_or("contract failed");
                        return Err(EvalErr { span: *span, msg: format!("contract failed: {lbl}") });
                    }
                }
                Ok(Flow::Next)
            }
            Stmt::Fail { msg, span, .. } => Err(EvalErr {
                span: *span,
                msg: format!("explicit fail: {}", msg.as_deref().unwrap_or("fail")),
            }),
            Stmt::Print { span, .. }
            | Stmt::BinaryWrite { span, .. }
            | Stmt::SimdStore { span, .. }
            | Stmt::Sha256CompressBlock { span, .. } => {
                Err(EvalErr { span: *span, msg: "unsupported comptime statement".into() })
            }
        }
    }

    fn eval_expr(&mut self, e: &Expr, locals: &mut [Val]) -> Result<Val, EvalErr> {
        self.tick(e.span)?;
        match &e.kind {
            ExprKind::LitF64(v) => Ok(Val::F64(canon_f64(*v))),
            ExprKind::LitI32(v) => Ok(Val::I32(*v)),
            ExprKind::LitU32(v) => Ok(Val::U32(*v)),
            ExprKind::LitI53(v) => Ok(Val::I53(*v)),
            ExprKind::LitI64(v) => Ok(Val::I64(*v)),
            ExprKind::LitU64(v) => Ok(Val::U64(*v)),
            ExprKind::LitBool(b) => Ok(Val::Bool(*b)),
            ExprKind::Local(l) => Ok(locals[l.0 as usize].clone()),
            ExprKind::Global(gid) => self.globals[gid.0 as usize]
                .clone()
                .ok_or_else(|| EvalErr {
                    span: e.span,
                    msg: format!("global `{}` not yet initialized for comptime read", self.module.globals[gid.0 as usize].name),
                }),
            ExprKind::BytesLit(bytes) => Ok(self.alloc_buf(BufBacking::U8(bytes.clone()), true)),
            ExprKind::ConstTable(data) => Ok(self.alloc_buf(BufBacking::from_const_table(data), true)),
            ExprKind::Un { op, arg } => {
                let v = self.eval_expr(arg, locals)?;
                match op {
                    UnOp::Not => Ok(Val::Bool(!v.as_bool(e.span)?)),
                    UnOp::Likely | UnOp::Unlikely => Ok(Val::Bool(v.as_bool(e.span)?)),
                    UnOp::BitNot => Ok(Val::I32(!(v.as_i64_wrap() as i32))),
                    UnOp::Neg => match e.ty {
                        Ty::F64 => Ok(Val::F64(canon_f64(-v.as_f64()))),
                        Ty::I32 => {
                            let x = v.as_i128(e.span)?;
                            int_val_for_ty(Ty::I32, -x, e.span)
                        }
                        Ty::I53 => {
                            let x = v.as_i128(e.span)?;
                            int_val_for_ty(Ty::I53, -x, e.span)
                        }
                        Ty::I64 => {
                            let x = v.as_i128(e.span)?;
                            int_val_for_ty(Ty::I64, -x, e.span)
                        }
                        _ => Err(EvalErr { span: e.span, msg: "unsupported negation type".into() }),
                    },
                }
            }
            ExprKind::Bin { op: BinOp::And, left, right } => {
                if !self.eval_expr(left, locals)?.as_bool(e.span)? {
                    Ok(Val::Bool(false))
                } else {
                    Ok(Val::Bool(self.eval_expr(right, locals)?.as_bool(e.span)?))
                }
            }
            ExprKind::Bin { op: BinOp::Or, left, right } => {
                if self.eval_expr(left, locals)?.as_bool(e.span)? {
                    Ok(Val::Bool(true))
                } else {
                    Ok(Val::Bool(self.eval_expr(right, locals)?.as_bool(e.span)?))
                }
            }
            ExprKind::Bin { op, left, right } => {
                let lv = self.eval_expr(left, locals)?;
                let rv = self.eval_expr(right, locals)?;
                eval_bin(*op, e.ty, left.ty, &lv, &rv, e.span)
            }
            ExprKind::I53Bin { op, left, right, spec_exact, .. } => {
                let lv = self.eval_expr(left, locals)?.as_i128(e.span)?;
                let rv = self.eval_expr(right, locals)?.as_i128(e.span)?;
                let r = match op {
                    BinOp::Add => lv.checked_add(rv),
                    BinOp::Sub => lv.checked_sub(rv),
                    BinOp::Mul => lv.checked_mul(rv),
                    _ => None,
                }
                .ok_or_else(|| EvalErr { span: e.span, msg: "integer arithmetic overflow".into() })?;
                if *spec_exact {
                    int_val_for_ty(Ty::I53, r, e.span)
                } else {
                    int_val_for_ty(e.ty, r, e.span)
                }
            }
            ExprKind::IntDiv { op, left, right, .. } => {
                let lv = self.eval_expr(left, locals)?.as_i128(e.span)?;
                let rv = self.eval_expr(right, locals)?.as_i128(e.span)?;
                eval_int_div(*op, lv, rv, e.span)
            }
            ExprKind::Wrap64Bin { op, left, right } => {
                let lv = self.eval_expr(left, locals)?;
                let rv = self.eval_expr(right, locals)?;
                eval_wrap64(*op, e.ty, &lv, &rv)
            }
            ExprKind::Bit64Un { op, arg } => {
                let v = self.eval_expr(arg, locals)?.as_u64_wrap();
                Ok(match op {
                    Bit64UnOp::Not => {
                        if e.ty == Ty::I64 { Val::I64((!v) as i64) } else { Val::U64(!v) }
                    }
                    Bit64UnOp::Clz => Val::I32(v.leading_zeros() as i32),
                    Bit64UnOp::Ctz => Val::I32(v.trailing_zeros() as i32),
                    Bit64UnOp::Popcnt => Val::I32(v.count_ones() as i32),
                })
            }
            ExprKind::FloatBits { op, args } => {
                let mut vs = Vec::with_capacity(args.len());
                for a in args {
                    vs.push(self.eval_expr(a, locals)?);
                }
                Ok(eval_float_bits(*op, &vs))
            }
            ExprKind::Cast { to, arg, mode } => {
                let v = self.eval_expr(arg, locals)?;
                eval_cast(*to, *mode, &v, e.span)
            }
            ExprKind::Math { op, args } => {
                let mut vs = Vec::with_capacity(args.len());
                for a in args {
                    vs.push(self.eval_expr(a, locals)?);
                }
                eval_math(*op, e.ty, &vs, e.span)
            }
            ExprKind::Clamp { val, lo, hi, .. } => {
                let v = self.eval_expr(val, locals)?;
                let l = self.eval_expr(lo, locals)?;
                let h = self.eval_expr(hi, locals)?;
                if e.ty == Ty::F64 {
                    let (vf, lf, hf) = (v.as_f64(), l.as_f64(), h.as_f64());
                    if lf.is_nan() || hf.is_nan() || lf > hf {
                        return Err(EvalErr { span: e.span, msg: "clamp: invalid bounds".into() });
                    }
                    let r = if vf < lf { lf } else if vf > hf { hf } else { vf };
                    Ok(Val::F64(canon_f64(r)))
                } else {
                    let (vi, li, hi_i) = (v.as_i128(e.span)?, l.as_i128(e.span)?, h.as_i128(e.span)?);
                    if li > hi_i {
                        return Err(EvalErr { span: e.span, msg: "clamp: invalid bounds".into() });
                    }
                    int_val_for_ty(e.ty, vi.clamp(li, hi_i), e.span)
                }
            }
            ExprKind::Ternary { cond, then_expr, else_expr } => {
                if self.eval_expr(cond, locals)?.as_bool(e.span)? {
                    self.eval_expr(then_expr, locals)
                } else {
                    self.eval_expr(else_expr, locals)
                }
            }
            ExprKind::Call { callee, args } => {
                let mut vs = Vec::with_capacity(args.len());
                for a in args {
                    vs.push(self.eval_expr(a, locals)?);
                }
                self.eval_call(*callee, vs, e.span)
            }
            ExprKind::NewTypedArray { kind, len, .. } => {
                let n = self.eval_expr(len, locals)?.as_i128(e.span)?;
                if n < 0 || (n as usize).saturating_mul(ta_elem_bytes(*kind)) > MAX_COMPTIME_TABLE_BYTES {
                    return Err(EvalErr {
                        span: e.span,
                        msg: format!("comptime TypedArray length {n} out of bounds"),
                    });
                }
                Ok(self.alloc_buf(BufBacking::new_zero(*kind, n as usize), false))
            }
            ExprKind::IndexGet { buf, index, .. } => {
                let bv = self.eval_expr(buf, locals)?;
                let iv = self.eval_expr(index, locals)?.as_i128(e.span)?;
                match bv {
                    Val::Buf { id, start, len, .. } => {
                        if iv < 0 || (iv as usize) >= len {
                            return Err(EvalErr {
                                span: e.span,
                                msg: format!("buffer read index {iv} out of bounds (length {len})"),
                            });
                        }
                        Ok(self.bufs[id].get(start + iv as usize))
                    }
                    Val::FixedArray(elems) => {
                        if iv < 0 || (iv as usize) >= elems.len() {
                            return Err(EvalErr {
                                span: e.span,
                                msg: format!("FixedArray index {iv} out of bounds"),
                            });
                        }
                        Ok(elems[iv as usize].clone())
                    }
                    _ => Err(EvalErr { span: e.span, msg: "expected indexable buffer".into() }),
                }
            }
            ExprKind::LengthGet { buf } => match self.eval_expr(buf, locals)? {
                Val::Buf { len, .. } => Ok(Val::I32(len as i32)),
                Val::FixedArray(elems) => Ok(Val::I32(elems.len() as i32)),
                _ => Err(EvalErr { span: e.span, msg: "expected buffer for `.length`".into() }),
            },
            ExprKind::Subarray { base, start, end, .. }
            | ExprKind::StrSlice { base, start, end, .. } => {
                let bv = self.eval_expr(base, locals)?;
                let s = self.eval_expr(start, locals)?.as_i128(e.span)?;
                let en = self.eval_expr(end, locals)?.as_i128(e.span)?;
                let Val::Buf { id, start: bstart, len, readonly } = bv else {
                    return Err(EvalErr { span: e.span, msg: "expected buffer for slice".into() });
                };
                if s < 0 || s > en || (en as usize) > len {
                    return Err(EvalErr {
                        span: e.span,
                        msg: format!("slice [{s}, {en}) out of bounds (length {len})"),
                    });
                }
                let ro = readonly || matches!(e.kind, ExprKind::StrSlice { .. });
                Ok(Val::Buf {
                    id,
                    start: bstart + s as usize,
                    len: (en - s) as usize,
                    readonly: ro,
                })
            }
            ExprKind::StrOp { op, args } => {
                let mut vs = Vec::with_capacity(args.len());
                for a in args {
                    vs.push(self.eval_expr(a, locals)?);
                }
                self.eval_str_op(*op, &vs, e.span)
            }
            ExprKind::StructLit { fields, eval_order, .. } => {
                let mut vals = vec![Val::Void; fields.len()];
                if eval_order.len() == fields.len() {
                    for &idx in eval_order {
                        vals[idx] = self.eval_expr(&fields[idx], locals)?;
                    }
                } else {
                    for (idx, f) in fields.iter().enumerate() {
                        vals[idx] = self.eval_expr(f, locals)?;
                    }
                }
                Ok(Val::Struct(vals))
            }
            ExprKind::UnionLit { arm_tag, fields, eval_order, .. } => {
                let mut vals = vec![Val::Void; fields.len()];
                if eval_order.len() == fields.len() {
                    for &idx in eval_order {
                        vals[idx] = self.eval_expr(&fields[idx], locals)?;
                    }
                } else {
                    for (idx, f) in fields.iter().enumerate() {
                        vals[idx] = self.eval_expr(f, locals)?;
                    }
                }
                Ok(Val::Union(*arm_tag, vals))
            }
            ExprKind::FieldGet { base, field_idx, .. } => match self.eval_expr(base, locals)? {
                Val::Struct(fields) => Ok(fields[*field_idx].clone()),
                _ => Err(EvalErr { span: e.span, msg: "expected struct value".into() }),
            },
            ExprKind::UnionTag { base, .. } => match self.eval_expr(base, locals)? {
                Val::Union(tag, _) => Ok(Val::I32(tag)),
                _ => Err(EvalErr { span: e.span, msg: "expected union value".into() }),
            },
            ExprKind::UnionFieldGet { base, field_idx, .. } => match self.eval_expr(base, locals)? {
                Val::Union(_, fields) => Ok(fields[*field_idx].clone()),
                _ => Err(EvalErr { span: e.span, msg: "expected union value".into() }),
            },
            ExprKind::FixedArrayLit { elems, .. } => {
                let mut vs = Vec::with_capacity(elems.len());
                for el in elems {
                    vs.push(self.eval_expr(el, locals)?);
                }
                Ok(Val::FixedArray(vs))
            }
            ExprKind::FixedArrayRepeat { fa_id, fill } => {
                let n = self.module.types.fixed_array_def(*fa_id).len as usize;
                let fv = self.eval_expr(fill, locals)?;
                Ok(Val::FixedArray(vec![fv; n]))
            }
            ExprKind::FixedArrayInit { fa_id, iv, body } => {
                let n = self.module.types.fixed_array_def(*fa_id).len as usize;
                let mut vs = Vec::with_capacity(n);
                for i in 0..n {
                    locals[iv.0 as usize] = Val::I32(i as i32);
                    vs.push(self.eval_expr(body, locals)?);
                }
                Ok(Val::FixedArray(vs))
            }
            ExprKind::FixedArrayWith { base, index, value, .. } => {
                let Val::FixedArray(mut elems) = self.eval_expr(base, locals)? else {
                    return Err(EvalErr { span: e.span, msg: "expected FixedArray value".into() });
                };
                let idx = self.eval_expr(index, locals)?.as_i128(e.span)?;
                let vv = self.eval_expr(value, locals)?;
                if idx < 0 || (idx as usize) >= elems.len() {
                    return Err(EvalErr {
                        span: e.span,
                        msg: format!("fixedArrayWith index {idx} out of bounds"),
                    });
                }
                elems[idx as usize] = vv;
                Ok(Val::FixedArray(elems))
            }
            ExprKind::RangedCheck { expr, lo, hi, .. } => {
                let v = self.eval_expr(expr, locals)?;
                let iv = v.as_i128(e.span)?;
                if iv < *lo || iv > *hi {
                    return Err(EvalErr {
                        span: e.span,
                        msg: format!("ranged value {iv} outside [{lo}, {hi}]"),
                    });
                }
                Ok(v)
            }
            ExprKind::Quantifier { is_forall, var, lo, hi, body } => {
                let l = self.eval_expr(lo, locals)?.as_i128(e.span)?;
                let h = self.eval_expr(hi, locals)?.as_i128(e.span)?;
                for k in l..h {
                    self.tick(e.span)?;
                    locals[var.0 as usize] = Val::I32(k as i32);
                    let ok = self.eval_expr(body, locals)?.as_bool(e.span)?;
                    if *is_forall && !ok {
                        return Ok(Val::Bool(false));
                    }
                    if !*is_forall && ok {
                        return Ok(Val::Bool(true));
                    }
                }
                Ok(Val::Bool(*is_forall))
            }
            _ => Err(EvalErr { span: e.span, msg: "unsupported expression in comptime builder".into() }),
        }
    }

    fn buf_as_u8_slice(&self, v: &Val, span: u32) -> Result<&[u8], EvalErr> {
        let Val::Buf { id, start, len, .. } = *v else {
            return Err(EvalErr { span, msg: "expected byte slice".into() });
        };
        let BufBacking::U8(ref bytes) = self.bufs[id] else {
            return Err(EvalErr { span, msg: "expected Uint8Array/Bytes slice".into() });
        };
        Ok(&bytes[start..start + len])
    }

    fn eval_str_op(&self, op: StrOp, args: &[Val], span: u32) -> Result<Val, EvalErr> {
        match op {
            StrOp::Eq => Ok(Val::Bool(
                self.buf_as_u8_slice(&args[0], span)? == self.buf_as_u8_slice(&args[1], span)?,
            )),
            StrOp::StartsWith => Ok(Val::Bool(
                self.buf_as_u8_slice(&args[0], span)?
                    .starts_with(self.buf_as_u8_slice(&args[1], span)?),
            )),
            StrOp::Contains => {
                let h = self.buf_as_u8_slice(&args[0], span)?;
                let n = self.buf_as_u8_slice(&args[1], span)?;
                Ok(Val::Bool(n.is_empty() || h.windows(n.len()).any(|w| w == n)))
            }
            StrOp::ContainsAsciiFold => {
                let h: Vec<u8> = self
                    .buf_as_u8_slice(&args[0], span)?
                    .iter()
                    .map(u8::to_ascii_lowercase)
                    .collect();
                let n: Vec<u8> = self
                    .buf_as_u8_slice(&args[1], span)?
                    .iter()
                    .map(u8::to_ascii_lowercase)
                    .collect();
                Ok(Val::Bool(n.is_empty() || h.windows(n.len()).any(|w| w == n.as_slice())))
            }
            StrOp::Compare => {
                let a = self.buf_as_u8_slice(&args[0], span)?;
                let b = self.buf_as_u8_slice(&args[1], span)?;
                Ok(Val::I32(match a.cmp(b) {
                    std::cmp::Ordering::Less => -1,
                    std::cmp::Ordering::Equal => 0,
                    std::cmp::Ordering::Greater => 1,
                }))
            }
            StrOp::Hash32 => {
                let b = self.buf_as_u8_slice(&args[0], span)?;
                let mut h: u32 = 2_166_136_261;
                for &x in b {
                    h = (h ^ x as u32).wrapping_mul(16_777_619);
                }
                Ok(Val::U32(h))
            }
        }
    }
}

pub(crate) fn eval_builder(
    module: &Module,
    target_gi: usize,
    kind: TaKind,
    len: u32,
    fill_fn: FnId,
    span: u32,
) -> Result<ConstTableData, EvalErr> {
    let mut env = EvalEnv {
        module,
        bufs: Vec::new(),
        globals: vec![None; module.globals.len()],
        steps: 0,
        depth: 0,
    };
    // Initialize preceding `const` globals so builders can read earlier constants/tables/bytes.
    for gi in 0..target_gi {
        let g = &module.globals[gi];
        if !g.is_const {
            continue;
        }
        let mut empty_locals = Vec::new();
        if let Ok(v) = env.eval_expr(&g.init, &mut empty_locals) {
            env.globals[gi] = Some(v);
        }
    }
    let out_val = env.alloc_buf(BufBacking::new_zero(kind, len as usize), false);
    let out_id = match out_val {
        Val::Buf { id, .. } => id,
        _ => unreachable!(),
    };
    let _ = env.eval_call(fill_fn, vec![out_val], span)?;
    let backing = env.bufs.swap_remove(out_id);
    Ok(backing.into_const_table(kind))
}

fn int_val_for_ty(ty: Ty, v: i128, span: u32) -> Result<Val, EvalErr> {
    match ty {
        Ty::I32 => {
            if v < i32::MIN as i128 || v > i32::MAX as i128 {
                Err(EvalErr { span, msg: format!("i32 overflow ({v})") })
            } else {
                Ok(Val::I32(v as i32))
            }
        }
        Ty::U32 => {
            if v < 0 || v > u32::MAX as i128 {
                Err(EvalErr { span, msg: format!("u32 overflow ({v})") })
            } else {
                Ok(Val::U32(v as u32))
            }
        }
        Ty::I53 => {
            if v < I53_MIN as i128 || v > I53_MAX as i128 {
                Err(EvalErr { span, msg: format!("i53 overflow ({v})") })
            } else {
                Ok(Val::I53(v as i64))
            }
        }
        Ty::I64 => {
            if v < i64::MIN as i128 || v > i64::MAX as i128 {
                Err(EvalErr { span, msg: format!("i64 overflow ({v})") })
            } else {
                Ok(Val::I64(v as i64))
            }
        }
        Ty::U64 => {
            if v < 0 || v > u64::MAX as i128 {
                Err(EvalErr { span, msg: format!("u64 overflow ({v})") })
            } else {
                Ok(Val::U64(v as u64))
            }
        }
        _ => Err(EvalErr { span, msg: "expected integer target type".into() }),
    }
}

fn eval_bin(op: BinOp, res_ty: Ty, op_ty: Ty, lv: &Val, rv: &Val, span: u32) -> Result<Val, EvalErr> {
    match op {
        BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            let b = if op_ty == Ty::F64 {
                let (a, b) = (lv.as_f64(), rv.as_f64());
                match op {
                    BinOp::Eq => a == b,
                    BinOp::Neq => a != b,
                    BinOp::Lt => a < b,
                    BinOp::Le => a <= b,
                    BinOp::Gt => a > b,
                    BinOp::Ge => a >= b,
                    _ => unreachable!(),
                }
            } else if op_ty == Ty::Bool {
                let (a, b) = (lv.as_bool(span)?, rv.as_bool(span)?);
                if op == BinOp::Eq { a == b } else { a != b }
            } else {
                let (a, b) = (lv.as_i128(span)?, rv.as_i128(span)?);
                match op {
                    BinOp::Eq => a == b,
                    BinOp::Neq => a != b,
                    BinOp::Lt => a < b,
                    BinOp::Le => a <= b,
                    BinOp::Gt => a > b,
                    BinOp::Ge => a >= b,
                    _ => unreachable!(),
                }
            };
            Ok(Val::Bool(b))
        }
        BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr | BinOp::UShr => {
            match res_ty {
                Ty::I64 => {
                    let (a, b) = (lv.as_i64_wrap(), rv.as_i64_wrap());
                    let r = match op {
                        BinOp::BitAnd => a & b,
                        BinOp::BitOr => a | b,
                        BinOp::BitXor => a ^ b,
                        BinOp::Shl => a.wrapping_shl((b & 63) as u32),
                        BinOp::Shr => a.wrapping_shr((b & 63) as u32),
                        BinOp::UShr => ((a as u64).wrapping_shr((b & 63) as u32)) as i64,
                        _ => unreachable!(),
                    };
                    Ok(Val::I64(r))
                }
                Ty::U64 => {
                    let (a, b) = (lv.as_u64_wrap(), rv.as_u64_wrap());
                    let r = match op {
                        BinOp::BitAnd => a & b,
                        BinOp::BitOr => a | b,
                        BinOp::BitXor => a ^ b,
                        BinOp::Shl => a.wrapping_shl((b & 63) as u32),
                        BinOp::Shr | BinOp::UShr => a.wrapping_shr((b & 63) as u32),
                        _ => unreachable!(),
                    };
                    Ok(Val::U64(r))
                }
                Ty::U32 => {
                    let (a, b) = (lv.as_u64_wrap() as u32, rv.as_u64_wrap() as u32);
                    let r = match op {
                        BinOp::BitAnd => a & b,
                        BinOp::BitOr => a | b,
                        BinOp::BitXor => a ^ b,
                        BinOp::Shl => a.wrapping_shl(b & 31),
                        BinOp::Shr => ((a as i32).wrapping_shr(b & 31)) as u32,
                        BinOp::UShr => a.wrapping_shr(b & 31),
                        _ => unreachable!(),
                    };
                    Ok(Val::U32(r))
                }
                _ => {
                    let (a, b) = (lv.as_i64_wrap() as i32, rv.as_i64_wrap() as i32);
                    let r = match op {
                        BinOp::BitAnd => a & b,
                        BinOp::BitOr => a | b,
                        BinOp::BitXor => a ^ b,
                        BinOp::Shl => a.wrapping_shl((b & 31) as u32),
                        BinOp::Shr => a.wrapping_shr((b & 31) as u32),
                        BinOp::UShr => ((a as u32).wrapping_shr((b & 31) as u32)) as i32,
                        _ => unreachable!(),
                    };
                    Ok(Val::I32(r))
                }
            }
        }
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
            if res_ty == Ty::F64 {
                let (a, b) = (lv.as_f64(), rv.as_f64());
                let r = match op {
                    BinOp::Add => a + b,
                    BinOp::Sub => a - b,
                    BinOp::Mul => a * b,
                    BinOp::Div => a / b,
                    BinOp::Mod => a % b,
                    _ => unreachable!(),
                };
                Ok(Val::F64(canon_f64(r)))
            } else if res_ty == Ty::U32 {
                let (a, b) = (lv.as_u64_wrap() as u32, rv.as_u64_wrap() as u32);
                let r = match op {
                    BinOp::Add => a.wrapping_add(b),
                    BinOp::Sub => a.wrapping_sub(b),
                    BinOp::Mul => a.wrapping_mul(b),
                    _ => return Err(EvalErr { span, msg: "unexpected u32 binary op".into() }),
                };
                Ok(Val::U32(r))
            } else {
                let (a, b) = (lv.as_i64_wrap() as i32, rv.as_i64_wrap() as i32);
                let r = match op {
                    BinOp::Add => a.wrapping_add(b),
                    BinOp::Sub => a.wrapping_sub(b),
                    BinOp::Mul => a.wrapping_mul(b),
                    _ => return Err(EvalErr { span, msg: "unexpected i32 binary op".into() }),
                };
                Ok(Val::I32(r))
            }
        }
        BinOp::And | BinOp::Or => unreachable!(),
    }
}

fn eval_int_div(op: IntDivOp, lv: i128, rv: i128, span: u32) -> Result<Val, EvalErr> {
    if rv == 0 {
        return Err(EvalErr { span, msg: "division or modulo by zero".into() });
    }
    match op {
        IntDivOp::CheckedIdiv => {
            let q = (lv as i32).checked_div(rv as i32).ok_or_else(|| EvalErr {
                span,
                msg: "signed i32 division overflow".into(),
            })?;
            Ok(Val::I32(q))
        }
        IntDivOp::CheckedImod => {
            let r = (lv as i32).checked_rem(rv as i32).ok_or_else(|| EvalErr {
                span,
                msg: "signed i32 modulo overflow".into(),
            })?;
            Ok(Val::I32(r))
        }
        IntDivOp::CheckedUdiv => Ok(Val::U32((lv as u32) / (rv as u32))),
        IntDivOp::CheckedUmod => Ok(Val::U32((lv as u32) % (rv as u32))),
        IntDivOp::CheckedI53Div => int_val_for_ty(Ty::I53, lv / rv, span),
        IntDivOp::CheckedI53Mod => int_val_for_ty(Ty::I53, lv % rv, span),
        IntDivOp::CheckedI64Div => {
            let q = (lv as i64).checked_div(rv as i64).ok_or_else(|| EvalErr {
                span,
                msg: "signed i64 division overflow".into(),
            })?;
            Ok(Val::I64(q))
        }
        IntDivOp::CheckedI64Mod => {
            let r = (lv as i64).checked_rem(rv as i64).ok_or_else(|| EvalErr {
                span,
                msg: "signed i64 modulo overflow".into(),
            })?;
            Ok(Val::I64(r))
        }
        IntDivOp::CheckedU64Div => Ok(Val::U64((lv as u64) / (rv as u64))),
        IntDivOp::CheckedU64Mod => Ok(Val::U64((lv as u64) % (rv as u64))),
    }
}

fn eval_wrap64(op: Wrap64Op, res_ty: Ty, lv: &Val, rv: &Val) -> Result<Val, EvalErr> {
    if res_ty == Ty::I64 {
        let (a, b) = (lv.as_i64_wrap(), rv.as_i64_wrap());
        let r = match op {
            Wrap64Op::Add => a.wrapping_add(b),
            Wrap64Op::Sub => a.wrapping_sub(b),
            Wrap64Op::Mul => a.wrapping_mul(b),
            Wrap64Op::Shl => a.wrapping_shl((b & 63) as u32),
            Wrap64Op::Shr => a.wrapping_shr((b & 63) as u32),
            Wrap64Op::Rotl => (a as u64).rotate_left((b & 63) as u32) as i64,
            Wrap64Op::Rotr => (a as u64).rotate_right((b & 63) as u32) as i64,
        };
        Ok(Val::I64(r))
    } else {
        let (a, b) = (lv.as_u64_wrap(), rv.as_u64_wrap());
        let r = match op {
            Wrap64Op::Add => a.wrapping_add(b),
            Wrap64Op::Sub => a.wrapping_sub(b),
            Wrap64Op::Mul => a.wrapping_mul(b),
            Wrap64Op::Shl => a.wrapping_shl((b & 63) as u32),
            Wrap64Op::Shr => a.wrapping_shr((b & 63) as u32),
            Wrap64Op::Rotl => a.rotate_left((b & 63) as u32),
            Wrap64Op::Rotr => a.rotate_right((b & 63) as u32),
        };
        Ok(Val::U64(r))
    }
}

fn eval_float_bits(op: FloatBitsOp, args: &[Val]) -> Val {
    match op {
        FloatBitsOp::F32ToBits => {
            let f = args[0].as_f64() as f32;
            let bits = if f.is_nan() { 0x7fc0_0000u32 } else { f.to_bits() };
            Val::U32(bits)
        }
        FloatBitsOp::F32FromBits => {
            let f = f32::from_bits(args[0].as_u64_wrap() as u32);
            Val::F64(canon_f64(f as f64))
        }
        FloatBitsOp::F64ToBits => Val::U64(canon_f64(args[0].as_f64()).to_bits()),
        FloatBitsOp::F64FromBits => Val::F64(canon_f64(f64::from_bits(args[0].as_u64_wrap()))),
        FloatBitsOp::F64Hi => Val::U32((canon_f64(args[0].as_f64()).to_bits() >> 32) as u32),
        FloatBitsOp::F64Lo => Val::U32(canon_f64(args[0].as_f64()).to_bits() as u32),
        FloatBitsOp::F64FromWords => {
            let hi = args[0].as_u64_wrap() & 0xffff_ffff;
            let lo = args[1].as_u64_wrap() & 0xffff_ffff;
            Val::F64(canon_f64(f64::from_bits((hi << 32) | lo)))
        }
    }
}

fn eval_cast(to: Ty, mode: CastMode, v: &Val, span: u32) -> Result<Val, EvalErr> {
    match to {
        Ty::F64 => Ok(Val::F64(canon_f64(v.as_f64()))),
        Ty::I32 => match mode {
            CastMode::Wrap => match *v {
                Val::F64(f) => Ok(Val::I32(js_to_i32_from_f64(f))),
                _ => Ok(Val::I32(v.as_i64_wrap() as i32)),
            },
            CastMode::Checked { .. } => match *v {
                Val::F64(f) => {
                    if !f.is_finite() {
                        return Err(EvalErr { span, msg: "i32 cast overflow (non-finite)".into() });
                    }
                    let t = f.trunc();
                    if t < i32::MIN as f64 || t > i32::MAX as f64 {
                        return Err(EvalErr { span, msg: format!("i32 cast overflow ({f})") });
                    }
                    Ok(Val::I32(t as i32))
                }
                _ => int_val_for_ty(Ty::I32, v.as_i128(span)?, span),
            },
        },
        Ty::U32 => match mode {
            CastMode::Wrap => match *v {
                Val::F64(f) => Ok(Val::U32(js_to_i32_from_f64(f) as u32)),
                _ => Ok(Val::U32(v.as_u64_wrap() as u32)),
            },
            CastMode::Checked { .. } => match *v {
                Val::F64(f) => {
                    if !f.is_finite() {
                        return Err(EvalErr { span, msg: "u32 cast overflow (non-finite)".into() });
                    }
                    let t = f.trunc();
                    if t < 0.0 || t > u32::MAX as f64 {
                        return Err(EvalErr { span, msg: format!("u32 cast overflow ({f})") });
                    }
                    Ok(Val::U32(t as u32))
                }
                _ => int_val_for_ty(Ty::U32, v.as_i128(span)?, span),
            },
        },
        Ty::I53 => match *v {
            Val::F64(f) => {
                if !f.is_finite() {
                    return Err(EvalErr { span, msg: "i53 cast overflow (non-finite)".into() });
                }
                let t = f.trunc();
                if t < I53_MIN as f64 || t > I53_MAX as f64 {
                    return Err(EvalErr { span, msg: format!("i53 cast overflow ({f})") });
                }
                Ok(Val::I53(t as i64))
            }
            _ => int_val_for_ty(Ty::I53, v.as_i128(span)?, span),
        },
        Ty::I64 => match mode {
            CastMode::Wrap => Ok(Val::I64(v.as_i64_wrap())),
            CastMode::Checked { .. } => int_val_for_ty(Ty::I64, v.as_i128(span)?, span),
        },
        Ty::U64 => match mode {
            CastMode::Wrap => Ok(Val::U64(v.as_u64_wrap())),
            CastMode::Checked { .. } => int_val_for_ty(Ty::U64, v.as_i128(span)?, span),
        },
        _ => Ok(v.clone()),
    }
}

fn eval_math(op: MathOp, res_ty: Ty, args: &[Val], span: u32) -> Result<Val, EvalErr> {
    match op {
        MathOp::Imul => Ok(Val::I32(
            (args[0].as_i64_wrap() as i32).wrapping_mul(args[1].as_i64_wrap() as i32),
        )),
        MathOp::Clz32 => Ok(Val::I32((args[0].as_u64_wrap() as u32).leading_zeros() as i32)),
        MathOp::Fround => Ok(Val::F64(canon_f64((args[0].as_f64() as f32) as f64))),
        MathOp::Sqrt => Ok(Val::F64(canon_f64(args[0].as_f64().sqrt()))),
        MathOp::Abs => {
            if res_ty == Ty::F64 {
                Ok(Val::F64(canon_f64(args[0].as_f64().abs())))
            } else {
                int_val_for_ty(res_ty, args[0].as_i128(span)?.abs(), span)
            }
        }
        MathOp::Floor => Ok(Val::F64(canon_f64(args[0].as_f64().floor()))),
        MathOp::Ceil => Ok(Val::F64(canon_f64(args[0].as_f64().ceil()))),
        MathOp::Trunc => Ok(Val::F64(canon_f64(args[0].as_f64().trunc()))),
        MathOp::Min => {
            if res_ty == Ty::F64 {
                let (a, b) = (args[0].as_f64(), args[1].as_f64());
                let r = if a.is_nan() || b.is_nan() {
                    f64::NAN
                } else if a == 0.0 && b == 0.0 {
                    if a.is_sign_negative() || b.is_sign_negative() { -0.0 } else { 0.0 }
                } else if a < b {
                    a
                } else {
                    b
                };
                Ok(Val::F64(canon_f64(r)))
            } else {
                int_val_for_ty(res_ty, args[0].as_i128(span)?.min(args[1].as_i128(span)?), span)
            }
        }
        MathOp::Max => {
            if res_ty == Ty::F64 {
                let (a, b) = (args[0].as_f64(), args[1].as_f64());
                let r = if a.is_nan() || b.is_nan() {
                    f64::NAN
                } else if a == 0.0 && b == 0.0 {
                    if a.is_sign_positive() || b.is_sign_positive() { 0.0 } else { -0.0 }
                } else if a > b {
                    a
                } else {
                    b
                };
                Ok(Val::F64(canon_f64(r)))
            } else {
                int_val_for_ty(res_ty, args[0].as_i128(span)?.max(args[1].as_i128(span)?), span)
            }
        }
        MathOp::F64TotalCmp => {
            let (a, b) = (args[0].as_f64(), args[1].as_f64());
            let r = match (a.is_nan(), b.is_nan()) {
                (true, true) => 0,
                (true, false) => 1,
                (false, true) => -1,
                (false, false) => {
                    if a < b {
                        -1
                    } else if a > b {
                        1
                    } else if a == 0.0 && b == 0.0 {
                        match (a.is_sign_negative(), b.is_sign_negative()) {
                            (true, false) => -1,
                            (false, true) => 1,
                            _ => 0,
                        }
                    } else {
                        0
                    }
                }
            };
            Ok(Val::I32(r))
        }
        MathOp::Sin | MathOp::Cos | MathOp::Tan | MathOp::Exp | MathOp::Log | MathOp::Pow => {
            Err(EvalErr { span, msg: "non-bit-exact Math op forbidden in comptime".into() })
        }
    }
}
