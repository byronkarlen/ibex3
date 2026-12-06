//! Strict CommonJS (CJS) lowering (`ModuleFormat::Cjs`) and compile-time JSON, Text, and
//! Bytes asset lowering (`ModuleFormat::Json`, `ModuleFormat::Text`, `ModuleFormat::Bytes`).
//!
//! @ref LLP 0006.004#2-static-commonjs-cjs-interop--dual-package-hygiene — strict CJS lowering & use-site ESM interop
//! @ref LLP 0006.004#3-json-text--binary-asset-imports — compile-time JSON, text & bytes assets

use ibex_bc::{FuncBuild, LiteralConst, ModuleBuilder, Opcode};
use oxc_ast::{AstKind, ast::*};
use oxc_semantic::Semantic;
use oxc_span::GetSpan;

use crate::{
    CompileError, Result,
    class::{BUILTIN_INTERNAL_BYTES_FROM_HEX, BUILTIN_OBJECT_ASSIGN, BUILTIN_OBJECT_FREEZE},
    debug_info::LineIndex,
    ir::Ir,
    lower::Lower,
    pool::Pools,
    scope::{CjsDepKind, SynthId},
};

/// Collect all static string-literal `require("spec")` calls in a CJS module, rejecting
/// any dynamic `require(expr)` or escaping `require` reference with exact `file:line:col`.
pub(crate) fn collect_cjs_requires(
    semantic: &Semantic<'_>,
    line_index: &LineIndex<'_>,
    file_label: &str,
) -> Result<Vec<(u32, String)>> {
    let scoping = semantic.scoping();
    let nodes = semantic.nodes();
    let mut out = Vec::new();
    for node in nodes.iter() {
        let AstKind::IdentifierReference(id) = node.kind() else {
            continue;
        };
        if id.name != "require" {
            continue;
        }
        // Ignore locally shadowed `require` bindings.
        if id
            .reference_id
            .get()
            .and_then(|r| scoping.get_reference(r).symbol_id())
            .is_some()
        {
            continue;
        }
        let parent = nodes.parent_node(node.id());
        if let AstKind::CallExpression(call) = parent.kind()
            && call.callee.without_parentheses().span() == id.span
        {
            if call.arguments.len() == 1
                && let Some(Expression::StringLiteral(lit)) = call.arguments[0]
                    .as_expression()
                    .map(|e| e.without_parentheses())
            {
                out.push((call.span.start, lit.value.display().to_string()));
                continue;
            }
            let (line, col) = line_index.line_col(call.span.start);
            return Err(CompileError::new(format!(
                "{file_label}:{line}:{col}: dynamic require() is disabled in capability-safe mode"
            )));
        }
        let (line, col) = line_index.line_col(id.span.start);
        return Err(CompileError::new(format!(
            "{file_label}:{line}:{col}: dynamic require() is disabled in capability-safe mode"
        )));
    }
    Ok(out)
}

impl<'a> Lower<'_, '_, 'a> {
    /// Initialize CJS `module` and `exports` synthetic bindings at the entry of a CJS module.
    pub(crate) fn init_cjs_bindings(&mut self) -> Result<()> {
        let mark = self.mark();
        let mods = self.synth_reg(SynthId::ModulesArray)?;
        let cjs_idx = self.alloc()?;
        self.number(cjs_idx, (self.analysis.num_modules + 2) as f64)?;
        let cjs_arr = self.alloc()?;
        self.emit(Opcode::GetByVal, &[cjs_arr, mods, cjs_idx]);
        let mod_idx = self.alloc()?;
        self.number(mod_idx, self.analysis.module_id as f64)?;
        let mod_obj = self.alloc()?;
        self.emit(Opcode::GetByVal, &[mod_obj, cjs_arr, mod_idx]);
        self.store_synth(SynthId::CjsModule, mod_obj)?;
        let exp_obj = self.alloc()?;
        self.get_id(exp_obj, mod_obj, "exports")?;
        self.store_synth(SynthId::CjsExports, exp_obj)?;
        self.release(mark);
        Ok(())
    }

    /// Populate `mods_arr[mod_id]` (the ESM namespace object for this CJS module) from
    /// `cjs_mods[mod_id].exports` so `import * as ns from "cjs"` and `return_module_namespace`
    /// observe all own enumerable properties of `module.exports` plus `default`.
    pub(crate) fn emit_cjs_export_bridge(&mut self) -> Result<()> {
        let mark = self.mark();
        let mods = self.synth_reg(SynthId::ModulesArray)?;
        let mod_idx = self.alloc()?;
        self.number(mod_idx, self.analysis.module_id as f64)?;
        let ns = self.alloc()?;
        self.emit(Opcode::GetByVal, &[ns, mods, mod_idx]);

        let mod_obj = self.alloc()?;
        self.load_synth(mod_obj, SynthId::CjsModule)?;
        let exp = self.alloc()?;
        self.get_id(exp, mod_obj, "exports")?;

        // If `exp` is an object or function, copy its own enumerable properties into `ns`.
        let is_obj = self.ir.label();
        let after_copy = self.ir.label();
        self.branch_is_object_or_fn(exp, is_obj)?;
        self.ir.jump(after_copy);
        self.ir.bind(is_obj);
        let ign = self.alloc()?;
        self.call_builtin(ign, BUILTIN_OBJECT_ASSIGN, &[ns, exp])?;
        self.ir.bind(after_copy);

        // Always expose `ns.default = module.exports` and freeze the ESM namespace facade.
        self.put_id(ns, "default", exp)?;
        let ign = self.alloc()?;
        self.call_builtin(ign, BUILTIN_OBJECT_FREEZE, &[ns])?;
        if self.analysis.freeze_cjs_exports {
            self.call_builtin(ign, crate::class::BUILTIN_HARDEN_EXPORT_GRAPH, &[exp])?;
            self.call_builtin(ign, BUILTIN_OBJECT_FREEZE, &[mod_obj])?;
        }
        self.release(mark);
        Ok(())
    }

    /// Lower a statically resolved CJS `require("spec")` call to `run_dep(dep_mod)` +
    /// reading the target module's exports (preserving partial `module.exports` on cycles).
    pub(crate) fn emit_cjs_require(
        &mut self,
        dst: u8,
        dep_mod: usize,
        dep_kind: CjsDepKind,
    ) -> Result<()> {
        let mark = self.mark();
        let mods = self.synth_reg(SynthId::ModulesArray)?;
        let run_idx = self.alloc()?;
        self.number(run_idx, self.analysis.num_modules as f64)?;
        let run_dep = self.alloc()?;
        self.emit(Opcode::GetByVal, &[run_dep, mods, run_idx]);
        let id_reg = self.alloc()?;
        self.number(id_reg, dep_mod as f64)?;
        let ign = self.alloc()?;
        self.emit(Opcode::Call1, &[ign, run_dep, id_reg]);

        match dep_kind {
            CjsDepKind::Cjs => {
                let cjs_idx = self.alloc()?;
                self.number(cjs_idx, (self.analysis.num_modules + 2) as f64)?;
                let cjs_arr = self.alloc()?;
                self.emit(Opcode::GetByVal, &[cjs_arr, mods, cjs_idx]);
                let mod_obj = self.alloc()?;
                self.emit(Opcode::GetByVal, &[mod_obj, cjs_arr, id_reg]);
                self.get_id(dst, mod_obj, "exports")?;
            }
            CjsDepKind::AssetDefault => {
                let ns = self.alloc()?;
                self.emit(Opcode::GetByVal, &[ns, mods, id_reg]);
                self.get_id(dst, ns, "default")?;
            }
            CjsDepKind::EsmNamespace => {
                self.emit(Opcode::GetByVal, &[dst, mods, id_reg]);
            }
        }
        self.release(mark);
        Ok(())
    }
}

// =============================================================================
// Compile-time JSON, Text, and Bytes Asset Modules
// =============================================================================

#[derive(Clone, Debug)]
enum JsonVal {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

/// Compile a `ModuleFormat::Json` asset directly into `.ibc` constant/template initializers
/// stored as `mods_arr[mod_id].default` (zero runtime `JSON.parse` cost).
pub(crate) fn build_json_asset_init(
    module: &mut ModuleBuilder,
    pools: &mut Pools,
    mod_id: usize,
    source: &str,
    file_label: &str,
) -> Result<FuncBuild> {
    let val = parse_json(source).map_err(|msg| CompileError::new(format!("{file_label}: {msg}")))?;
    let mut ir = Ir::default();
    let num_params = 1u16;
    let mut next_reg = num_params;
    let mut max_regs = num_params.max(1);
    let mut num_ics = 0u16;

    let val_reg = alloc_r(&mut next_reg, &mut max_regs)?;
    emit_json_val(
        &val,
        val_reg,
        &mut ir,
        module,
        pools,
        &mut next_reg,
        &mut max_regs,
    )?;

    emit_store_default_export(
        &mut ir,
        module,
        pools,
        mod_id,
        val_reg,
        &mut next_reg,
        &mut max_regs,
        &mut num_ics,
    )?;
    ir.emit(Opcode::RetUndef, &[]);

    let empty = LineIndex::new("");
    let (code, handlers, _) = ir.finish(num_params, num_params, &mut max_regs, &empty)?;
    Ok(FuncBuild {
        name_str: module.intern_string(&format!("<json:{file_label}>")),
        num_regs: max_regs.max(1),
        num_params,
        num_ics,
        num_upvalues: 0,
        flags: 0,
        code,
        handlers,
    })
}

/// Compile a `ModuleFormat::Text` asset into a `.ibc` interned string exported as `default`.
pub(crate) fn build_text_asset_init(
    module: &mut ModuleBuilder,
    pools: &mut Pools,
    mod_id: usize,
    source: &str,
    file_label: &str,
) -> Result<FuncBuild> {
    let mut ir = Ir::default();
    let num_params = 1u16;
    let mut next_reg = num_params;
    let mut max_regs = num_params.max(1);
    let mut num_ics = 0u16;

    let str_reg = alloc_r(&mut next_reg, &mut max_regs)?;
    let [a, b, c, d] = module.intern_string(source).to_le_bytes();
    ir.emit(Opcode::LoadStr, &[str_reg, a, b, c, d]);

    emit_store_default_export(
        &mut ir,
        module,
        pools,
        mod_id,
        str_reg,
        &mut next_reg,
        &mut max_regs,
        &mut num_ics,
    )?;
    ir.emit(Opcode::RetUndef, &[]);

    let empty = LineIndex::new("");
    let (code, handlers, _) = ir.finish(num_params, num_params, &mut max_regs, &empty)?;
    Ok(FuncBuild {
        name_str: module.intern_string(&format!("<text:{file_label}>")),
        num_regs: max_regs.max(1),
        num_params,
        num_ics,
        num_upvalues: 0,
        flags: 0,
        code,
        handlers,
    })
}

/// Compile a `ModuleFormat::Bytes` asset into an immutable hex-encoded `.ibc` string
/// materialized into a `Uint8Array` via internal builtin `406` (`InternalBytesFromHex`).
pub(crate) fn build_bytes_asset_init(
    module: &mut ModuleBuilder,
    pools: &mut Pools,
    mod_id: usize,
    bytes: &[u8],
    file_label: &str,
) -> Result<FuncBuild> {
    let mut hex = String::with_capacity(bytes.len() * 2);
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for &b in bytes {
        hex.push(HEX[(b >> 4) as usize] as char);
        hex.push(HEX[(b & 0x0f) as usize] as char);
    }

    let mut ir = Ir::default();
    let num_params = 1u16;
    let mut next_reg = num_params;
    let mut max_regs = num_params.max(1);
    let mut num_ics = 0u16;

    let hex_reg = alloc_r(&mut next_reg, &mut max_regs)?;
    let [a, b, c, d] = module.intern_string(&hex).to_le_bytes();
    ir.emit(Opcode::LoadStr, &[hex_reg, a, b, c, d]);

    let ta_reg = alloc_r(&mut next_reg, &mut max_regs)?;
    let [blo, bhi] = BUILTIN_INTERNAL_BYTES_FROM_HEX.to_le_bytes();
    ir.emit(Opcode::CallBuiltin, &[ta_reg, blo, bhi, hex_reg, 1]);

    emit_store_default_export(
        &mut ir,
        module,
        pools,
        mod_id,
        ta_reg,
        &mut next_reg,
        &mut max_regs,
        &mut num_ics,
    )?;
    ir.emit(Opcode::RetUndef, &[]);

    let empty = LineIndex::new("");
    let (code, handlers, _) = ir.finish(num_params, num_params, &mut max_regs, &empty)?;
    Ok(FuncBuild {
        name_str: module.intern_string(&format!("<bytes:{file_label}>")),
        num_regs: max_regs.max(1),
        num_params,
        num_ics,
        num_upvalues: 0,
        flags: 0,
        code,
        handlers,
    })
}

fn alloc_r(next_reg: &mut u16, max_regs: &mut u16) -> Result<u8> {
    if *next_reg >= 256 {
        return Err(CompileError::new("asset initializer exceeds 256 registers"));
    }
    let r = *next_reg as u8;
    *next_reg += 1;
    *max_regs = (*max_regs).max(*next_reg);
    Ok(r)
}

#[allow(clippy::too_many_arguments)]
fn emit_store_default_export(
    ir: &mut Ir,
    module: &mut ModuleBuilder,
    pools: &mut Pools,
    mod_id: usize,
    val_reg: u8,
    next_reg: &mut u16,
    max_regs: &mut u16,
    num_ics: &mut u16,
) -> Result<()> {
    let idx_reg = alloc_r(next_reg, max_regs)?;
    emit_usize(ir, module, pools, idx_reg, mod_id)?;
    let ns_reg = alloc_r(next_reg, max_regs)?;
    ir.emit(Opcode::GetByVal, &[ns_reg, 0, idx_reg]);
    let atom = u16::try_from(module.intern_string("default"))
        .map_err(|_| CompileError::new("more than 65536 property atoms"))?;
    let ic = *num_ics as u8;
    *num_ics += 1;
    let [alo, ahi] = atom.to_le_bytes();
    ir.emit(Opcode::PutById, &[ns_reg, val_reg, alo, ahi, ic]);
    let ign = alloc_r(next_reg, max_regs)?;
    let [flo, fhi] = BUILTIN_OBJECT_FREEZE.to_le_bytes();
    ir.emit(Opcode::CallBuiltin, &[ign, flo, fhi, ns_reg, 1]);
    Ok(())
}

fn emit_usize(
    ir: &mut Ir,
    module: &mut ModuleBuilder,
    pools: &mut Pools,
    dst: u8,
    n: usize,
) -> Result<()> {
    if n == 0 {
        ir.emit(Opcode::LoadZero, &[dst]);
    } else if n <= i8::MAX as usize {
        ir.emit(Opcode::LoadI8, &[dst, n as u8]);
    } else {
        let cid = pools.constant(module, n as f64)?;
        let [lo, hi] = cid.to_le_bytes();
        ir.emit(Opcode::LoadConstF64, &[dst, lo, hi]);
    }
    Ok(())
}

fn json_to_literal_const(v: &JsonVal, module: &mut ModuleBuilder) -> Option<LiteralConst> {
    match v {
        JsonVal::Null => Some(LiteralConst::Null),
        JsonVal::Bool(b) => Some(LiteralConst::Bool(*b)),
        JsonVal::Num(n) => Some(LiteralConst::F64(*n)),
        JsonVal::Str(s) => Some(LiteralConst::Str(module.intern_string(s))),
        JsonVal::Arr(_) | JsonVal::Obj(_) => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_json_val(
    val: &JsonVal,
    dst: u8,
    ir: &mut Ir,
    module: &mut ModuleBuilder,
    pools: &mut Pools,
    next_reg: &mut u16,
    max_regs: &mut u16,
) -> Result<()> {
    match val {
        JsonVal::Null => ir.emit(Opcode::LoadNull, &[dst]),
        JsonVal::Bool(true) => ir.emit(Opcode::LoadTrue, &[dst]),
        JsonVal::Bool(false) => ir.emit(Opcode::LoadFalse, &[dst]),
        JsonVal::Num(n) => {
            if *n == 0.0 && n.is_sign_positive() {
                ir.emit(Opcode::LoadZero, &[dst]);
            } else if *n != 0.0 && *n >= i8::MIN as f64 && *n <= i8::MAX as f64 && n.fract() == 0.0
            {
                ir.emit(Opcode::LoadI8, &[dst, *n as i8 as u8]);
            } else {
                let cid = pools.constant(module, *n)?;
                let [lo, hi] = cid.to_le_bytes();
                ir.emit(Opcode::LoadConstF64, &[dst, lo, hi]);
            }
        }
        JsonVal::Str(s) => {
            let [a, b, c, d] = module.intern_string(s).to_le_bytes();
            ir.emit(Opcode::LoadStr, &[dst, a, b, c, d]);
        }
        JsonVal::Arr(items) => {
            let all_lit = items
                .iter()
                .all(|x| !matches!(x, JsonVal::Arr(_) | JsonVal::Obj(_)));
            if all_lit && !items.is_empty() && items.len() <= u16::MAX as usize {
                let tmpl: Vec<LiteralConst> = items
                    .iter()
                    .map(|x| json_to_literal_const(x, module).unwrap())
                    .collect();
                let tid = module.add_arr_template(tmpl);
                let [lo, hi] = tid.to_le_bytes();
                ir.emit(Opcode::NewArrayWithBuffer, &[dst, lo, hi]);
            } else {
                let cap = items.len().min(u16::MAX as usize) as u16;
                let [lo, hi] = cap.to_le_bytes();
                ir.emit(Opcode::NewArray, &[dst, lo, hi]);
                let saved = *next_reg;
                let elem = alloc_r(next_reg, max_regs)?;
                for item in items {
                    emit_json_val(item, elem, ir, module, pools, next_reg, max_regs)?;
                    ir.emit(Opcode::ArrayPush, &[dst, elem]);
                }
                *next_reg = saved;
            }
        }
        JsonVal::Obj(entries) => {
            let mut seen = std::collections::HashSet::new();
            let can_tmpl = !entries.is_empty()
                && entries.len() <= 64
                && entries.iter().all(|(k, v)| {
                    k != "__proto__"
                        && seen.insert(k.as_str())
                        && !matches!(v, JsonVal::Arr(_) | JsonVal::Obj(_))
                });
            if can_tmpl {
                let mut tmpl = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    let kid = module.intern_string(k);
                    let lit = json_to_literal_const(v, module).unwrap();
                    tmpl.push((kid, lit));
                }
                let tid = module.add_obj_template(tmpl);
                let [lo, hi] = tid.to_le_bytes();
                ir.emit(Opcode::NewObjectWithBuffer, &[dst, lo, hi]);
            } else {
                ir.emit(Opcode::NewObject, &[dst, entries.len().min(255) as u8]);
                let saved = *next_reg;
                let key_reg = alloc_r(next_reg, max_regs)?;
                let val_reg = alloc_r(next_reg, max_regs)?;
                for (k, v) in entries {
                    emit_json_val(v, val_reg, ir, module, pools, next_reg, max_regs)?;
                    let [a, b, c, d] = module.intern_string(k).to_le_bytes();
                    ir.emit(Opcode::LoadStr, &[key_reg, a, b, c, d]);
                    ir.emit(Opcode::PutByVal, &[dst, key_reg, val_reg]);
                }
                *next_reg = saved;
            }
        }
    }
    Ok(())
}

// Strict RFC 8259 JSON parser (zero external dependencies).
struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

fn parse_json(src: &str) -> std::result::Result<JsonVal, String> {
    let mut p = JsonParser {
        bytes: src.as_bytes(),
        pos: 0,
    };
    p.skip_ws();
    let v = p.parse_val(0)?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!("invalid JSON: trailing bytes at offset {}", p.pos));
    }
    Ok(v)
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b' ' | b'\t' | b'\n' | b'\r')
        {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_val(&mut self, depth: usize) -> std::result::Result<JsonVal, String> {
        if depth > 256 {
            return Err("invalid JSON: nesting depth exceeded".into());
        }
        self.skip_ws();
        match self.peek() {
            Some(b'n') => {
                self.expect_bytes(b"null")?;
                Ok(JsonVal::Null)
            }
            Some(b't') => {
                self.expect_bytes(b"true")?;
                Ok(JsonVal::Bool(true))
            }
            Some(b'f') => {
                self.expect_bytes(b"false")?;
                Ok(JsonVal::Bool(false))
            }
            Some(b'"') => Ok(JsonVal::Str(self.parse_string()?)),
            Some(b'[') => {
                self.pos += 1;
                self.skip_ws();
                let mut items = Vec::new();
                if self.peek() == Some(b']') {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(items));
                }
                loop {
                    items.push(self.parse_val(depth + 1)?);
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            return Ok(JsonVal::Arr(items));
                        }
                        _ => return Err(format!("invalid JSON array at offset {}", self.pos)),
                    }
                }
            }
            Some(b'{') => {
                self.pos += 1;
                self.skip_ws();
                let mut entries = Vec::new();
                if self.peek() == Some(b'}') {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(entries));
                }
                loop {
                    self.skip_ws();
                    let k = self.parse_string()?;
                    self.skip_ws();
                    if self.peek() != Some(b':') {
                        return Err(format!("invalid JSON object ':' expected at {}", self.pos));
                    }
                    self.pos += 1;
                    let v = self.parse_val(depth + 1)?;
                    entries.push((k, v));
                    self.skip_ws();
                    match self.peek() {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            return Ok(JsonVal::Obj(entries));
                        }
                        _ => return Err(format!("invalid JSON object at offset {}", self.pos)),
                    }
                }
            }
            Some(b'-' | b'0'..=b'9') => Ok(JsonVal::Num(self.parse_number()?)),
            _ => Err(format!("invalid JSON value at offset {}", self.pos)),
        }
    }

    fn expect_bytes(&mut self, lit: &[u8]) -> std::result::Result<(), String> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(format!("invalid JSON token at offset {}", self.pos))
        }
    }

    fn parse_number(&mut self) -> std::result::Result<f64, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        match self.peek() {
            Some(b'0') => self.pos += 1,
            Some(b'1'..=b'9') => {
                while matches!(self.peek(), Some(b'0'..=b'9')) {
                    self.pos += 1;
                }
            }
            _ => return Err(format!("invalid JSON number at offset {start}")),
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!("invalid JSON fraction at offset {}", self.pos));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            if !matches!(self.peek(), Some(b'0'..=b'9')) {
                return Err(format!("invalid JSON exponent at offset {}", self.pos));
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        let s = core::str::from_utf8(&self.bytes[start..self.pos]).unwrap();
        s.parse::<f64>()
            .map_err(|_| format!("invalid JSON number {s:?}"))
    }

    fn parse_string(&mut self) -> std::result::Result<String, String> {
        if self.peek() != Some(b'"') {
            return Err(format!("expected JSON string at offset {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            match b {
                b'"' => {
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    self.pos += 1;
                    let esc = self
                        .peek()
                        .ok_or_else(|| "unterminated JSON string escape".to_string())?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000C}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let code = self.parse_hex4()?;
                            if (0xD800..=0xDBFF).contains(&code)
                                && self.bytes.get(self.pos..self.pos + 2) == Some(b"\\u")
                            {
                                self.pos += 2;
                                let lo = self.parse_hex4()?;
                                if (0xDC00..=0xDFFF).contains(&lo) {
                                    let cp = 0x10000
                                        + (((code as u32 - 0xD800) << 10) | (lo as u32 - 0xDC00));
                                    out.push(char::from_u32(cp).unwrap_or('\u{FFFD}'));
                                } else {
                                    out.push('\u{FFFD}');
                                }
                            } else {
                                out.push(char::from_u32(code as u32).unwrap_or('\u{FFFD}'));
                            }
                        }
                        _ => return Err(format!("invalid JSON escape \\{}", esc as char)),
                    }
                }
                0x00..=0x1F => {
                    return Err(format!("unescaped control char in JSON at {}", self.pos));
                }
                _ => {
                    let s = core::str::from_utf8(&self.bytes[self.pos..])
                        .map_err(|_| "invalid UTF-8 in JSON string".to_string())?;
                    let ch = s.chars().next().unwrap();
                    out.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
        }
        Err("unterminated JSON string".into())
    }

    fn parse_hex4(&mut self) -> std::result::Result<u16, String> {
        let slice = self
            .bytes
            .get(self.pos..self.pos + 4)
            .ok_or_else(|| "truncated \\u escape in JSON".to_string())?;
        self.pos += 4;
        let s = core::str::from_utf8(slice).map_err(|_| "bad \\u escape".to_string())?;
        u16::from_str_radix(s, 16).map_err(|_| format!("invalid \\u{s} escape"))
    }
}
