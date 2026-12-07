//! Mutation & output-perturbation helpers for `--spec-strength` (`spec_guard.rs`).

use crate::ir::*;
use crate::types::Ty;

pub(crate) fn perturb_returns(stmts: &mut [Stmt], ret_ty: Ty, delta: i32) {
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

pub(crate) fn collect_mutant_sites(stmts: &[Stmt], limit: usize) -> Vec<(u32, String)> {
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

pub(crate) fn apply_mutant_site(stmts: &mut [Stmt], target_idx: usize) -> bool {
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

pub(crate) const SPEC_STRENGTH_DRIVER_JS: &str = r#"
const __origLog = console.log.bind(console);
const print = () => {};
console.log = () => {};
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
      __origLog("DEGEN " + name + "\t" + pct + "\t" + bestK);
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
  else if (pool.length > 0) __origLog("PERT_SURV " + p.fnName + "\t" + p.label);
}
__origLog("PERT_KILLED " + pertKilled);

let mutKilled = 0;
for (const m of __muts) {
  const pool = __validPool[m.fnName] || [];
  const params = __targets[m.fnName].params;
  let killed = false;
  for (const args of pool) {
    try { m.fn(...__clone(args, params)); } catch (_) { killed = true; break; }
  }
  if (killed) mutKilled++;
  else if (pool.length > 0) __origLog("MUT_SURV " + m.fnName + "\t" + m.line + "\t" + m.desc);
}
__origLog("MUT_KILLED " + mutKilled);
"#;
