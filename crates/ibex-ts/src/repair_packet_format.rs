//! Pretty-printing, JSON formatting, and template Houdini helpers for repair packets.

use super::*;

/// Pretty-print a `TypedIR` expression as valid `.ibx.ts` source syntax.
/// When `unbrand_scalars` is `true`, branded scalar leaves/fields/calls are wrapped in
/// `unbrand(...)` so generated guards/bridges never trigger `IBX1045`.
pub(crate) fn pretty_ir_expr(e: &Expr, ctx: &PrettyCtx<'_>, unbrand_scalars: bool) -> String {
    let wrap_brand = |s: String, has_brand: bool| -> String {
        if unbrand_scalars && has_brand {
            format!("unbrand({s})")
        } else {
            s
        }
    };
    match &e.kind {
        ExprKind::Local(l) => {
            let name = ctx
                .local_names
                .get(l.0 as usize)
                .cloned()
                .unwrap_or_else(|| format!("v{}", l.0));
            let branded = e.brand.is_some()
                || ctx.local_brands.get(l.0 as usize).copied().flatten().is_some();
            wrap_brand(name, branded)
        }
        ExprKind::Global(g) => {
            let name = ctx
                .global_names
                .get(g.0 as usize)
                .cloned()
                .unwrap_or_else(|| format!("g{}", g.0));
            let branded = e.brand.is_some()
                || ctx.global_brands.get(g.0 as usize).copied().flatten().is_some();
            wrap_brand(name, branded)
        }
        ExprKind::LitI32(v) => v.to_string(),
        ExprKind::LitU32(v) => format!("u32({v})"),
        ExprKind::LitI53(v) => format!("i53({v})"),
        ExprKind::LitF64(v) => {
            let s = format!("{v:?}");
            if s.contains('.') || s.contains('e') || s.contains('E') {
                s
            } else {
                format!("{s}.0")
            }
        }
        ExprKind::LitBool(b) => if *b { "true" } else { "false" }.to_owned(),
        ExprKind::RangedCheck { expr, .. } => pretty_ir_expr(expr, ctx, unbrand_scalars),
        ExprKind::Un { op, arg } => match op {
            UnOp::Neg => format!("(-{})", pretty_ir_expr(arg, ctx, true)),
            UnOp::Not => format!("(!{})", pretty_ir_expr(arg, ctx, false)),
            UnOp::BitNot => format!("(~{})", pretty_ir_expr(arg, ctx, true)),
            UnOp::Likely => format!("likely({})", pretty_ir_expr(arg, ctx, false)),
            UnOp::Unlikely => format!("unlikely({})", pretty_ir_expr(arg, ctx, false)),
        },
        ExprKind::I53Bin { op, left, right, .. } => {
            let l = pretty_ir_expr(left, ctx, true);
            let r = pretty_ir_expr(right, ctx, true);
            let sym = bin_op_str(*op);
            format!("({l} {sym} {r})")
        }
        ExprKind::Bin { op, left, right } => {
            if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                && matches!(left.ty, Ty::I32 | Ty::U32)
            {
                let l = pretty_ir_expr(left, ctx, true);
                let r = pretty_ir_expr(right, ctx, true);
                return match (left.ty, op) {
                    (Ty::U32, BinOp::Add) => format!("(({l} + {r}) >>> 0)"),
                    (Ty::U32, BinOp::Sub) => format!("(({l} - {r}) >>> 0)"),
                    (Ty::U32, BinOp::Mul) => format!("(Math.imul({l}, {r}) >>> 0)"),
                    (_, BinOp::Add) => format!("(({l} + {r}) | 0)"),
                    (_, BinOp::Sub) => format!("(({l} - {r}) | 0)"),
                    _ => format!("Math.imul({l}, {r})"),
                };
            }
            let unb = !matches!(op, BinOp::And | BinOp::Or);
            let l = pretty_ir_expr(left, ctx, unb);
            let r = pretty_ir_expr(right, ctx, unb);
            let sym = bin_op_str(*op);
            format!("({l} {sym} {r})")
        }
        ExprKind::IntDiv { op, left, right, .. } => {
            let l = pretty_ir_expr(left, ctx, true);
            let r = pretty_ir_expr(right, ctx, true);
            let name = match op {
                IntDivOp::CheckedIdiv | IntDivOp::CheckedI53Div | IntDivOp::CheckedI64Div => "idiv",
                IntDivOp::CheckedImod | IntDivOp::CheckedI53Mod | IntDivOp::CheckedI64Mod => "imod",
                IntDivOp::CheckedUdiv | IntDivOp::CheckedU64Div => "udiv",
                IntDivOp::CheckedUmod | IntDivOp::CheckedU64Mod => "umod",
            };
            format!("{name}({l}, {r})")
        }
        ExprKind::Cast { to, arg, .. } => {
            if *to == arg.ty {
                return pretty_ir_expr(arg, ctx, unbrand_scalars);
            }
            let a = pretty_ir_expr(arg, ctx, true);
            match to {
                Ty::I32 => format!("i32({a})"),
                Ty::U32 => format!("u32({a})"),
                Ty::I53 => format!("i53({a})"),
                Ty::I64 => format!("i64({a})"),
                Ty::U64 => format!("u64({a})"),
                Ty::F64 => format!("f64({a})"),
                _ => a,
            }
        }
        ExprKind::FieldGet { base, struct_id, field_idx } => {
            let b = pretty_ir_expr(base, ctx, false);
            let fdef = &ctx.types.struct_def(*struct_id).fields[*field_idx];
            wrap_brand(format!("{b}.{}", fdef.name), fdef.brand.is_some())
        }
        ExprKind::UnionFieldGet { base, struct_id, field_idx, .. } => {
            let b = pretty_ir_expr(base, ctx, false);
            let fdef = &ctx.types.struct_def(*struct_id).fields[*field_idx];
            wrap_brand(format!("{b}.{}", fdef.name), fdef.brand.is_some())
        }
        ExprKind::SlabAtField { slab, struct_id, index, field_idx, .. } => {
            let s = pretty_ir_expr(slab, ctx, false);
            let i = pretty_ir_expr(index, ctx, true);
            let fdef = &ctx.types.struct_def(*struct_id).fields[*field_idx];
            wrap_brand(format!("{s}.at({i}).{}", fdef.name), fdef.brand.is_some())
        }
        ExprKind::IndexGet { buf, index, .. } => {
            format!("{}[{}]", pretty_ir_expr(buf, ctx, false), pretty_ir_expr(index, ctx, true))
        }
        ExprKind::BinaryRead { kind, buf, offset, .. } => {
            let helper = match kind {
                BinaryKind::U16 => "readU16LE",
                BinaryKind::I16 => "readI16LE",
                BinaryKind::I32 => "readI32LE",
                BinaryKind::U32 => "readU32LE",
                BinaryKind::I64 => "readI64LE",
                BinaryKind::U64 => "readU64LE",
                BinaryKind::F32 => "readF32LE",
                BinaryKind::F64 => "readF64LE",
                BinaryKind::U16BE => "readU16BE",
                BinaryKind::I16BE => "readI16BE",
                BinaryKind::I32BE => "readI32BE",
                BinaryKind::U32BE => "readU32BE",
                BinaryKind::I64BE => "readI64BE",
                BinaryKind::U64BE => "readU64BE",
                BinaryKind::F32BE => "readF32BE",
                BinaryKind::F64BE => "readF64BE",
            };
            format!(
                "{helper}({}, {})",
                pretty_ir_expr(buf, ctx, false),
                pretty_ir_expr(offset, ctx, true)
            )
        }
        ExprKind::BufFormatWrite { kind, buf, offset, value, .. } => {
            let h = match kind {
                BufFormatKind::Bytes => "writeBytes",
                BufFormatKind::I32Dec => "writeI32Dec",
                BufFormatKind::U32Dec => "writeU32Dec",
                BufFormatKind::F64Dec => "writeF64Dec",
                BufFormatKind::JsonStr => "writeJsonStr",
            };
            format!("{h}({}, {}, {})", pretty_ir_expr(buf, ctx, false), pretty_ir_expr(offset, ctx, true), pretty_ir_expr(value, ctx, true))
        }
        ExprKind::ParseF64 { buf, start, end, .. } => format!(
            "parseF64({}, {}, {})",
            pretty_ir_expr(buf, ctx, false), pretty_ir_expr(start, ctx, true), pretty_ir_expr(end, ctx, true)
        ),
        ExprKind::LengthGet { buf } => format!("{}.length", pretty_ir_expr(buf, ctx, false)),
        ExprKind::Call { callee, args } => {
            let fname = ctx
                .fn_names
                .get(callee.0 as usize)
                .map(String::as_str)
                .unwrap_or("fn");
            let a: Vec<String> = args.iter().map(|x| pretty_ir_expr(x, ctx, false)).collect();
            let branded = ctx
                .fn_ret_brands
                .get(callee.0 as usize)
                .copied()
                .flatten()
                .is_some();
            wrap_brand(format!("{fname}({})", a.join(", ")), branded)
        }
        ExprKind::Math { op, args } => {
            let a: Vec<String> = args.iter().map(|x| pretty_ir_expr(x, ctx, true)).collect();
            let m = match op {
                MathOp::Sqrt => "Math.sqrt",
                MathOp::Abs => "Math.abs",
                MathOp::Floor => "Math.floor",
                MathOp::Ceil => "Math.ceil",
                MathOp::Trunc => "Math.trunc",
                MathOp::Min => "Math.min",
                MathOp::Max => "Math.max",
                MathOp::Imul => "Math.imul",
                MathOp::Clz32 => "Math.clz32",
                MathOp::Fround => "Math.fround",
                MathOp::F64TotalCmp => "f64TotalCmp",
                MathOp::Sin => "Math.sin",
                MathOp::Cos => "Math.cos",
                MathOp::Tan => "Math.tan",
                MathOp::Exp => "Math.exp",
                MathOp::Log => "Math.log",
                MathOp::Pow => "Math.pow",
            };
            format!("{m}({})", a.join(", "))
        }
        ExprKind::Ternary { cond, then_expr, else_expr } => format!(
            "({} ? {} : {})",
            pretty_ir_expr(cond, ctx, false),
            pretty_ir_expr(then_expr, ctx, unbrand_scalars),
            pretty_ir_expr(else_expr, ctx, unbrand_scalars)
        ),
        ExprKind::Clamp { val, lo, hi, .. } => format!(
            "clamp({}, {}, {})",
            pretty_ir_expr(val, ctx, true),
            pretty_ir_expr(lo, ctx, true),
            pretty_ir_expr(hi, ctx, true)
        ),
        ExprKind::ValueArrayPop { arr } => format!("{}.pop()", pretty_ir_expr(arr, ctx, false)),
        ExprKind::ValueArrayClear { arr } => format!("{}.clear()", pretty_ir_expr(arr, ctx, false)),
        ExprKind::Old(inner) => format!("old({})", pretty_ir_expr(inner, ctx, false)),
        ExprKind::BytesLit(bs) => {
            let s = String::from_utf8_lossy(bs);
            if s.len() > 24 {
                format!("bytes({:?}...)", &s[..21])
            } else {
                format!("bytes({s:?})")
            }
        }
        ExprKind::ResultVal => "result".to_owned(),
        _ => "expr".to_owned(),
    }
}

pub(super) fn bin_op_str(op: BinOp) -> &'static str {
    match op {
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
        BinOp::UShr => ">>>",
        BinOp::Eq => "===",
        BinOp::Neq => "!==",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "&&",
        BinOp::Or => "||",
    }
}

/// Format repair packets as compact machine-readable JSON for AI coding agents (`--explain`).
pub fn format_repair_packets_json(packets: &[RepairPacket]) -> String {
    let mut out = String::from("{\"repairPackets\":[");
    for (i, p) in packets.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"id\":");
        push_json_str(&mut out, &p.obligation_id);
        out.push_str(",\"file\":");
        push_json_str(&mut out, &p.file);
        out.push_str(",\"fn\":");
        push_json_str(&mut out, &p.fn_name);
        out.push_str(",\"kind\":");
        push_json_str(&mut out, p.kind);
        let _ = write!(out, ",\"line\":{},\"col\":{},\"goal\":", p.line, p.col);
        push_json_str(&mut out, &p.goal);
        out.push_str(",\"status\":");
        push_json_str(&mut out, p.classification.as_str());
        out.push_str(",\"missingBridge\":");
        push_json_str(&mut out, &p.missing_bridge);
        out.push_str(",\"knownFacts\":[");
        for (j, f) in p.known_facts.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            push_json_str(&mut out, f);
        }
        out.push_str("],\"vertex\":{");
        for (j, (k, v)) in p.vertex.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            push_json_str(&mut out, k);
            let _ = write!(out, ":{v}");
        }
        out.push_str("},\"suggestedPatches\":[");
        for (j, sp) in p.suggested_patches.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            out.push_str("{\"editClass\":");
            push_json_str(&mut out, sp.edit_class);
            out.push_str(",\"patch\":");
            push_json_str(&mut out, &sp.patch);
            out.push_str(",\"rationale\":");
            push_json_str(&mut out, &sp.rationale);
            if let Some(a) = sp.insert_at {
                out.push_str(",\"insertAt\":{\"file\":");
                push_json_str(&mut out, sp.insert_file.as_deref().unwrap_or(&p.file));
                let _ = write!(
                    out,
                    ",\"start\":{},\"end\":{},\"line\":{},\"col\":{}}}",
                    a.start, a.end, a.line, a.col
                );
            } else {
                out.push_str(",\"insertAt\":null");
            }
            out.push('}');
        }
        out.push_str("]}");
    }
    out.push_str("]}");
    out
}

/// Format verified facts at a given source line (`--facts-at [file:]<line>`).
pub fn format_facts_at_line(snapshots: &[LineFacts], target_line: u32) -> String {
    format_facts_at_file_line(snapshots, None, target_line)
}

fn find_facts_at_file_line<'a>(
    snapshots: &'a [LineFacts],
    file_filter: Option<&str>,
    target_line: u32,
) -> Option<&'a LineFacts> {
    let mut best: Option<&LineFacts> = None;
    for s in snapshots {
        if let Some(ff) = file_filter
            && s.file != ff
            && !s.file.ends_with(ff)
        {
            continue;
        }
        if s.line == target_line {
            return Some(s);
        }
        if s.line < target_line
            && target_line - s.line <= 5
            && best.is_none_or(|b| s.line >= b.line)
        {
            best = Some(s);
        }
    }
    best
}

/// Format verified facts matching an optional file suffix and target line (`--facts-at file.ibx.ts:42`).
pub fn format_facts_at_file_line(
    snapshots: &[LineFacts],
    file_filter: Option<&str>,
    target_line: u32,
) -> String {
    let Some(snap) = find_facts_at_file_line(snapshots, file_filter, target_line) else {
        return format!("No verified DBM facts recorded near line {target_line}.\n");
    };
    let mut out = format!(
        "ibex-ts facts @ {}:{} (fn `{}`):\n",
        snap.file, snap.line, snap.fn_name
    );
    if snap.facts.is_empty() {
        out.push_str("  (top — no tight scalar/relational bounds)\n");
    } else {
        for f in &snap.facts {
            let _ = writeln!(out, "  • {f}");
        }
    }
    out
}

/// Format `--facts-at` lookup as a single JSON object (embedded inside unified CLI JSON output).
pub fn format_facts_at_file_line_json(
    snapshots: &[LineFacts],
    file_filter: Option<&str>,
    target_line: u32,
) -> String {
    let Some(snap) = find_facts_at_file_line(snapshots, file_filter, target_line) else {
        return format!(
            "{{\"requestedLine\":{target_line},\"found\":false,\"facts\":[]}}"
        );
    };
    let mut out = format!("{{\"requestedLine\":{target_line},\"found\":true,\"file\":");
    push_json_str(&mut out, &snap.file);
    let _ = write!(out, ",\"line\":{},\"fn\":", snap.line);
    push_json_str(&mut out, &snap.fn_name);
    out.push_str(",\"facts\":[");
    for (i, f) in snap.facts.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(&mut out, f);
    }
    out.push_str("]}");
    out
}

/// 1-round Template Houdini: given an entry state and a loop-step closure, test simple candidate
/// zone atoms (`0 <= v`, `v <= len`, `v <= param`) and return the maximal inductive subset!
pub(crate) fn run_template_houdini<F>(
    entry: &Dbm,
    vmap: &FnVarMap,
    step_fn: &mut F,
) -> Vec<String>
where
    F: FnMut(&Dbm) -> Dbm,
{
    if entry.is_bottom() {
        return Vec::new();
    }
    let mut cands: Vec<(usize, usize, i128, String)> = Vec::new();
    for (&_lid, &v) in &vmap.local_var {
        let name = &vmap.names[v];
        if entry.diff_upper(0, v).is_some_and(|c| c <= 0) {
            cands.push((0, v, 0, format!("{name} >= 0")));
        }
        for &lv in vmap.len_var.values() {
            let lname = &vmap.names[lv];
            if entry.diff_upper(v, lv).is_some_and(|c| c <= 0) {
                cands.push((v, lv, 0, format!("{name} <= {lname}")));
            }
        }
    }
    cands.truncate(24);
    if cands.is_empty() {
        return Vec::new();
    }

    let mut active: Vec<bool> = vec![true; cands.len()];
    for _ in 0..8 {
        let mut assume = Dbm::top(entry.len());
        for (i, &(a, b, c, _)) in cands.iter().enumerate() {
            if active[i] {
                assume.add_diff(a, b, c);
            }
        }
        if assume.is_bottom() {
            return Vec::new();
        }
        let post = step_fn(&assume);
        let mut dropped = false;
        for (i, &(a, b, c, _)) in cands.iter().enumerate() {
            if active[i] && !post.diff_upper(a, b).is_some_and(|d| d <= c) {
                active[i] = false;
                dropped = true;
            }
        }
        if !dropped {
            break;
        }
    }

    cands
        .into_iter()
        .enumerate()
        .filter_map(|(i, (_, _, _, text))| active[i].then_some(text))
        .take(4)
        .collect()
}
