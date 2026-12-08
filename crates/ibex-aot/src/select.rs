//! Selective AOT function selection, `.cpuprofile`/manifest parsing, native `.text`
//! symbol-size measurement, and absolute `__TEXT` KiB budget packing.
//!
//! @ref LLP 0005.006#1-selective-aot-cli-per-function-text-report--absolute-__text-cap — selective AOT & __TEXT cap

use crate::{CompileAotOptions, EmitOptions, compile_c_to_object, emit_c_module_with_options};
use ibex_bc::verify_module_header;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

/// Call-frame key extracted from Chrome DevTools `.cpuprofile` so duplicate or anonymous
/// functions are disambiguated by `(functionName, url, lineNumber)`.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct ProfileFrameKey {
    pub name: String,
    pub url: String,
    /// 0-based line number from `.cpuprofile` (`-1` if absent).
    pub line_number: i64,
}

/// Parsed hot-function selection manifest (from explicit JSON list, weighted `hot` list,
/// or Chrome DevTools `.cpuprofile` emitted by `ibex-inspect`).
#[derive(Clone, Debug, Default)]
pub struct SelectionManifest {
    /// Explicit function selector -> positive hotness weight (higher = hotter).
    pub weights: BTreeMap<String, u64>,
    /// Profile call-frame `(functionName, url, lineNumber)` -> positive hotness weight.
    pub profile_weights: BTreeMap<ProfileFrameKey, u64>,
}

impl SelectionManifest {
    /// Total profile/explicit weight accumulated for a given function name (helper for tests/diagnostics).
    pub fn total_weight_for_name(&self, name: &str) -> u64 {
        let mut total = self.weights.get(name).copied().unwrap_or(0);
        for (k, &w) in &self.profile_weights {
            if k.name == name {
                total = total.saturating_add(w);
            }
        }
        total
    }
}

/// Per-function native `.text` breakdown entry.
#[derive(Clone, Debug)]
pub struct FnTextEntry {
    pub fn_id: u32,
    pub name: String,
    pub compiled: bool,
    pub weight: u64,
    pub text_bytes: u64,
}

/// Result of selective AOT planning and native `.text` measurement.
#[derive(Clone, Debug)]
pub struct AotTextReport {
    pub compile_mask: Vec<bool>,
    pub entries: Vec<FnTextEntry>,
    pub other_text_bytes: u64,
    pub total_text_bytes: u64,
    pub budget_bytes: Option<u64>,
    /// Explicit manifest selectors that matched no function in the compiled module.
    pub unmatched_selectors: Vec<String>,
}

impl AotTextReport {
    pub fn compiled_count(&self) -> usize {
        self.entries.iter().filter(|e| e.compiled).count()
    }

    pub fn format_report(&self) -> String {
        let mut out = String::new();
        let compiled = self.compiled_count();
        let total_fn = self.entries.len();
        let total_kib = (self.total_text_bytes as f64) / 1024.0;
        let _ = writeln!(
            out,
            "AOT __TEXT report (compiled {compiled}/{total_fn} functions, {total_kib:.2} KiB / {} bytes):",
            self.total_text_bytes
        );
        let mut sorted = self.entries.clone();
        sorted.sort_by(|a, b| {
            b.compiled
                .cmp(&a.compiled)
                .then_with(|| b.text_bytes.cmp(&a.text_bytes))
                .then_with(|| b.weight.cmp(&a.weight))
                .then_with(|| a.fn_id.cmp(&b.fn_id))
        });
        for e in &sorted {
            let kib = (e.text_bytes as f64) / 1024.0;
            let status = if e.compiled {
                format!("[AOT, weight={}]", e.weight)
            } else {
                "[interpreted]".to_owned()
            };
            let _ = writeln!(
                out,
                "  fn#{:<4} {:<24} {:>8} B  ({:>6.2} KiB)  {status}",
                e.fn_id,
                format!("\"{}\"", e.name),
                e.text_bytes,
                kib
            );
        }
        if self.other_text_bytes > 0 {
            let kib = (self.other_text_bytes as f64) / 1024.0;
            let _ = writeln!(
                out,
                "  {:<31} {:>8} B  ({:>6.2} KiB)  [entry/helpers]",
                "(other .text)", self.other_text_bytes, kib
            );
        }
        match self.budget_bytes {
            Some(cap) => {
                let cap_kib = (cap as f64) / 1024.0;
                let _ = writeln!(
                    out,
                    "Total AOT .text: {} bytes ({total_kib:.2} KiB) [budget: {cap_kib:.2} KiB / {cap} bytes]",
                    self.total_text_bytes
                );
            }
            None => {
                let _ = writeln!(
                    out,
                    "Total AOT .text: {} bytes ({total_kib:.2} KiB)",
                    self.total_text_bytes
                );
            }
        }
        out
    }
}

/// Measured `.text` symbol sizes extracted from a compiled AOT `.o` object file.
#[derive(Clone, Debug, Default)]
pub struct MeasuredObjectText {
    pub fn_sizes: BTreeMap<u32, u64>,
    pub other_text_bytes: u64,
    pub total_text_bytes: u64,
}

/// Load and parse a selection manifest or `.cpuprofile` JSON file from disk.
pub fn load_selection_manifest(path: &Path) -> Result<SelectionManifest, String> {
    let raw = std::fs::read_to_string(path)
        .map_err(|e| format!("failed to read AOT selection manifest {}: {e}", path.display()))?;
    parse_selection_manifest(&raw)
        .map_err(|e| format!("invalid AOT selection manifest {}: {e}", path.display()))
}

/// Automatically select loop-bearing compute kernels and their hot helper callees from an
/// `.ibc` module for selective AOT, leaving cold OO/setup glue in bytecode to avoid bloat.
pub fn auto_select_manifest(ibc: &[u8]) -> Result<SelectionManifest, String> {
    use crate::analyze::{DecodedOp, analyze_function, is_aot_eligible};
    let view = verify_module_header(ibc).map_err(|e| format!("invalid .ibc: {e}"))?;
    let nf = view.header.num_functions as usize;
    let mut fas = Vec::with_capacity(nf);
    let mut names = Vec::with_capacity(nf);
    for fn_id in 0..nf {
        let meta = view
            .function_meta(fn_id as u32)
            .ok_or_else(|| format!("missing meta for fn#{fn_id}"))?;
        let name = view
            .string_entry(meta.name_str)
            .map(|s| String::from_utf8_lossy(s.raw).into_owned())
            .unwrap_or_default();
        fas.push(analyze_function(&view, fn_id as u32)?);
        names.push(name);
    }

    let large_module = nf > 96;
    let mut base_scores = vec![0u64; nf];
    let mut seed_fns: BTreeSet<usize> = BTreeSet::new();
    for (fn_id, fa) in fas.iter().enumerate() {
        if !is_aot_eligible(fa) {
            continue;
        }
        if fn_id as u32 == view.header.entry_func || names[fn_id] == "<script>" {
            continue;
        }
        let mut compute = 0u64;
        let mut call_count = 0u32;
        for inst in &fa.insts {
            if matches!(
                inst.op,
                DecodedOp::IncAndJLessN { .. }
                    | DecodedOp::JLessN { .. }
                    | DecodedOp::JLeN { .. }
                    | DecodedOp::AddN { .. }
                    | DecodedOp::SubN { .. }
                    | DecodedOp::MulN { .. }
                    | DecodedOp::DivN { .. }
                    | DecodedOp::AddI8N { .. }
                    | DecodedOp::BitAndI8N { .. }
                    | DecodedOp::BitAndU16N { .. }
                    | DecodedOp::ShlI8 { .. }
                    | DecodedOp::ShrI8 { .. }
                    | DecodedOp::UShrI8 { .. }
                    | DecodedOp::BitAnd { .. }
                    | DecodedOp::BitOr { .. }
                    | DecodedOp::BitXor { .. }
                    | DecodedOp::BitNot { .. }
                    | DecodedOp::Shl { .. }
                    | DecodedOp::Shr { .. }
                    | DecodedOp::UShr { .. }
                    | DecodedOp::GetByVal { .. }
                    | DecodedOp::PutByVal { .. }
                    | DecodedOp::GetByIdx { .. }
                    | DecodedOp::PutByIdx { .. }
            ) {
                compute += 10;
            } else if matches!(
                inst.op,
                DecodedOp::Add { .. }
                    | DecodedOp::Sub { .. }
                    | DecodedOp::Mul { .. }
                    | DecodedOp::Div { .. }
                    | DecodedOp::Mod { .. }
                    | DecodedOp::Lt { .. }
                    | DecodedOp::Le { .. }
                    | DecodedOp::Gt { .. }
                    | DecodedOp::Ge { .. }
                    | DecodedOp::JLess { .. }
                    | DecodedOp::StrictEq { .. }
                    | DecodedOp::StrictNeq { .. }
                    | DecodedOp::JStrictEqI8 { .. }
                    | DecodedOp::JStrictNeqI8 { .. }
                    | DecodedOp::JTypeOf { .. }
                    | DecodedOp::JNullish { .. }
                    | DecodedOp::JNotNullish { .. }
            ) {
                compute += 6;
            } else if matches!(
                inst.op,
                DecodedOp::Call { .. }
                    | DecodedOp::Call0 { .. }
                    | DecodedOp::Call1 { .. }
                    | DecodedOp::Call2 { .. }
                    | DecodedOp::Call3 { .. }
                    | DecodedOp::CallThis0 { .. }
                    | DecodedOp::CallThis1 { .. }
                    | DecodedOp::CallThis2 { .. }
                    | DecodedOp::CallProp0 { .. }
                    | DecodedOp::CallProp1 { .. }
                    | DecodedOp::CallProp2 { .. }
                    | DecodedOp::Construct { .. }
            ) {
                let is_inline_leaf_call = match inst.op {
                    DecodedOp::CallProp1 { atom, .. } | DecodedOp::CallProp2 { atom, .. } => view
                        .string_entry(u32::from(atom))
                        .filter(|se| !se.is_two_byte)
                        .is_some_and(|se| {
                            matches!(
                                se.raw,
                                b"charCodeAt" | b"codePointAt" | b"indexOf" | b"slice" | b"push"
                            )
                        }),
                    _ => false,
                };
                if is_inline_leaf_call {
                    compute += 10;
                } else {
                    call_count += 1;
                }
            }
        }
        let code_len = fa.meta.code_len as u64;
        let density = ((compute * 256) / code_len.max(64)).min(240);
        // @ref LLP 0007.023#24-aot-inline_prim_to_f64--inline-mathminmax--density-weighted---aot-select-auto-num_optrs-emitrs-dispatch_fast_inlineh-selectrs — size-density weighted AOT auto-select
        if fa.has_loops {
            if large_module {
                // On large libraries (>96 fns), pack compact compute/scanner loops by value-per-byte
                // so a single giant fallback function does not exhaust the __TEXT budget.
                if !fa.counted_loops.is_empty() && compute > 0 && call_count <= 4 {
                    let raw = (fa.counted_loops.len() as u64).min(4) * 1000 + 400 + density;
                    base_scores[fn_id] = ((raw * 512) / code_len.max(256)).max(1);
                    seed_fns.insert(fn_id);
                } else if compute >= 40 && call_count <= 12 && code_len <= 2048 {
                    let raw = (fa.counted_loops.len() as u64).min(4) * 600 + 360 + density;
                    base_scores[fn_id] = ((raw * 512) / code_len.max(256)).max(1);
                    seed_fns.insert(fn_id);
                } else if call_count <= 2 && code_len <= 1024 && density >= 25 {
                    let s = 300 + density + ((1024 - code_len) / 4);
                    base_scores[fn_id] = s;
                    seed_fns.insert(fn_id);
                }
            } else if !fa.counted_loops.is_empty() {
                let raw = (fa.counted_loops.len() as u64).min(4) * 1000 + 400 + density;
                base_scores[fn_id] = ((raw * 512) / code_len.max(256)).max(1);
                seed_fns.insert(fn_id);
            } else if code_len <= 1024 {
                let s = 300 + density + ((1024 - code_len) / 4);
                base_scores[fn_id] = s;
                seed_fns.insert(fn_id);
            } else if code_len <= 4096 && density >= 35 {
                let s = 220 + density;
                base_scores[fn_id] = s;
                seed_fns.insert(fn_id);
            }
        } else if !large_module && fa.is_pure_leaf && compute > 0 && code_len <= 1024 {
            base_scores[fn_id] = density.max(1);
        }
    }
    if seed_fns.is_empty() && !large_module {
        for (fn_id, fa) in fas.iter().enumerate() {
            if is_aot_eligible(fa) && fa.has_loops {
                base_scores[fn_id] = (fa.counted_loops.len() as u64) * 1000 + 200;
                seed_fns.insert(fn_id);
            }
        }
    }

    // 3-hop call-graph expansion from loop-bearing functions: pull in helper functions
    // and methods referenced by name or direct closure creation inside loops (eliminates
    // AOT<->interpreter trampoline overhead on OO/codec kernels like richards & fflate).
    // Hop 2 is restricted to tiny leaf-sized helpers (<= 192 bytes) to avoid pulling cold code.
    let mut frontier = seed_fns.clone();
    let mut visited = seed_fns;
    let max_hops = if large_module { 1u64 } else { 3u64 };
    for hop in 0..max_hops {
        let mut called_names: BTreeSet<String> = BTreeSet::new();
        let mut direct_ids: BTreeSet<usize> = BTreeSet::new();
        for &fid in &frontier {
            for inst in &fas[fid].insts {
                match inst.op {
                    DecodedOp::GetById { atom, .. }
                    | DecodedOp::CallProp0 { atom, .. }
                    | DecodedOp::CallProp1 { atom, .. }
                    | DecodedOp::CallProp2 { atom, .. }
                    | DecodedOp::GetGlobalById { atom, .. } => {
                        if let Some(se) = view.string_entry(u32::from(atom)) {
                            let s = String::from_utf8_lossy(se.raw);
                            if !s.is_empty() {
                                called_names.insert(s.into_owned());
                            }
                        }
                    }
                    DecodedOp::NewClosure { fn_id, .. } | DecodedOp::NewClosure1 { fn_id, .. } => {
                        direct_ids.insert(fn_id as usize);
                    }
                    _ => {}
                }
            }
        }
        let max_len = match hop {
            0 => 1024,
            1 => 768,
            _ => 192,
        };
        let mut next_frontier = BTreeSet::new();
        for (fn_id, fa) in fas.iter().enumerate() {
            let is_direct = direct_ids.contains(&fn_id);
            let hop_cap = if hop == 0 && is_direct { 2048 } else { max_len };
            if visited.contains(&fn_id)
                || fn_id as u32 == view.header.entry_func
                || !is_aot_eligible(fa)
                || fa.meta.code_len > hop_cap
            {
                continue;
            }
            let n = &names[fn_id];
            if is_direct || (!n.is_empty() && called_names.contains(n)) {
                let bonus = if hop == 0 && is_direct && fa.has_loops {
                    1200
                } else {
                    match hop {
                        0 => 260,
                        1 => 140,
                        _ => 70,
                    }
                };
                base_scores[fn_id] = base_scores[fn_id].max(bonus);
                visited.insert(fn_id);
                next_frontier.insert(fn_id);
            }
        }
        frontier = next_frontier;
        if frontier.is_empty() {
            break;
        }
    }

    let mut scored: Vec<(u64, u32)> = base_scores
        .into_iter()
        .enumerate()
        .filter(|&(_, s)| s > 0)
        .map(|(id, s)| (s, id as u32))
        .collect();
    scored.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    let mut manifest = SelectionManifest::default();
    let mut total_bc = 0u64;
    for (score, fn_id) in scored.into_iter().take(48) {
        let bc = fas[fn_id as usize].meta.code_len as u64;
        if total_bc > 0 && total_bc + bc > 20_480 {
            continue;
        }
        total_bc += bc;
        manifest.weights.insert(format!("fn#{fn_id}"), score);
    }
    Ok(manifest)
}

/// Parse an explicit function manifest (`["a", "b"]`, `{"functions":[...]}`, `{"hot":[...]}`)
/// or a Chrome DevTools `.cpuprofile` JSON emitted by `ibex-inspect`.
pub fn parse_selection_manifest(json: &str) -> Result<SelectionManifest, String> {
    let val = parse_json(json)?;
    let mut weights = BTreeMap::new();
    let mut profile_weights = BTreeMap::new();

    match val {
        JsonVal::Array(items) => {
            add_function_list(&mut weights, &items)?;
        }
        JsonVal::Object(map) => {
            if let Some(nodes_val) = map.get("nodes") {
                parse_cpuprofile(&map, nodes_val, &mut profile_weights)?;
            } else if let Some(hot_val) = map.get("hot") {
                let JsonVal::Array(items) = hot_val else {
                    return Err("\"hot\" must be a JSON array".to_owned());
                };
                for (idx, item) in items.iter().enumerate() {
                    match item {
                        JsonVal::Str(name) => {
                            let w = (items.len() - idx) as u64;
                            *weights.entry(name.clone()).or_insert(0) += w.max(1);
                        }
                        JsonVal::Object(obj) => {
                            let name = obj
                                .get("name")
                                .or_else(|| obj.get("function"))
                                .or_else(|| obj.get("functionName"))
                                .and_then(JsonVal::as_str)
                                .ok_or("entry in \"hot\" missing string \"name\"")?;
                            let w = match obj
                                .get("weight")
                                .or_else(|| obj.get("time_us"))
                                .or_else(|| obj.get("fuel"))
                                .or_else(|| obj.get("hits"))
                                .or_else(|| obj.get("samples"))
                            {
                                Some(v) => v.as_exact_u64().ok_or_else(|| {
                                    format!("weight for \"{name}\" must be a non-negative integer")
                                })?,
                                None => (items.len() - idx) as u64,
                            }
                            .max(1);
                            *weights.entry(name.to_owned()).or_insert(0) += w;
                        }
                        _ => return Err("entries in \"hot\" must be strings or objects".to_owned()),
                    }
                }
            } else if let Some(funcs_val) = map.get("functions") {
                let JsonVal::Array(items) = funcs_val else {
                    return Err("\"functions\" must be a JSON array".to_owned());
                };
                add_function_list(&mut weights, items)?;
            } else {
                return Err(
                    "expected JSON array, {\"functions\": [...]}, {\"hot\": [...]}, or Chrome .cpuprofile (\"nodes\")"
                        .to_owned(),
                );
            }
        }
        _ => {
            return Err("manifest root must be a JSON array or object".to_owned());
        }
    }

    Ok(SelectionManifest {
        weights,
        profile_weights,
    })
}

fn add_function_list(weights: &mut BTreeMap<String, u64>, items: &[JsonVal]) -> Result<(), String> {
    let n = items.len();
    for (idx, item) in items.iter().enumerate() {
        let priority = (n - idx) as u64;
        match item {
            JsonVal::Str(name) => {
                *weights.entry(name.clone()).or_insert(0) += priority.max(1);
            }
            JsonVal::Num(num) => {
                if !num.is_finite() || *num < 0.0 || num.fract() != 0.0 || *num > (u32::MAX as f64) {
                    return Err(format!(
                        "function ID in manifest must be a non-negative integer, got {num}"
                    ));
                }
                let id = *num as u32;
                *weights.entry(format!("fn#{id}")).or_insert(0) += priority.max(1);
            }
            _ => {
                return Err("function list entries must be function name strings or numeric IDs".to_owned());
            }
        }
    }
    Ok(())
}

fn parse_cpuprofile(
    root: &BTreeMap<String, JsonVal>,
    nodes_val: &JsonVal,
    profile_weights: &mut BTreeMap<ProfileFrameKey, u64>,
) -> Result<(), String> {
    let JsonVal::Array(nodes) = nodes_val else {
        return Err(".cpuprofile \"nodes\" must be an array".to_owned());
    };
    let mut id_to_key: HashMap<u64, ProfileFrameKey> = HashMap::new();
    let mut hit_weights: BTreeMap<ProfileFrameKey, u64> = BTreeMap::new();

    for node in nodes {
        let JsonVal::Object(obj) = node else {
            continue;
        };
        let Some(id) = obj.get("id").and_then(JsonVal::as_exact_u64) else {
            continue;
        };
        let Some(JsonVal::Object(cf)) = obj.get("callFrame") else {
            continue;
        };
        let fn_name = cf
            .get("functionName")
            .and_then(JsonVal::as_str)
            .unwrap_or("");
        let url = cf.get("url").and_then(JsonVal::as_str).unwrap_or("");
        let line_number = cf
            .get("lineNumber")
            .and_then(JsonVal::as_exact_i64)
            .unwrap_or(-1);
        if fn_name == "(root)" || url == "[native]" || (fn_name.is_empty() && line_number < 0) {
            continue;
        }
        let key = ProfileFrameKey {
            name: fn_name.to_owned(),
            url: url.to_owned(),
            line_number,
        };
        id_to_key.insert(id, key.clone());
        let hits = obj.get("hitCount").and_then(JsonVal::as_exact_u64).unwrap_or(0);
        if hits > 0 {
            *hit_weights.entry(key).or_insert(0) += hits;
        }
    }

    // Prefer Chrome DevTools / ibex-inspect forward-interval exclusive sample durations.
    let mut interval_weights: BTreeMap<ProfileFrameKey, u64> = BTreeMap::new();
    if let (Some(JsonVal::Array(samples)), Some(JsonVal::Array(deltas))) =
        (root.get("samples"), root.get("timeDeltas"))
        && !samples.is_empty()
        && samples.len() == deltas.len()
    {
        let start_time = root.get("startTime").and_then(JsonVal::as_u64).unwrap_or(0);
        let end_time = root.get("endTime").and_then(JsonVal::as_u64).unwrap_or(start_time);
        let mut elapsed = start_time;
        for (i, sample_val) in samples.iter().enumerate() {
            let dt_here = deltas[i].as_u64().unwrap_or(0);
            elapsed = elapsed.saturating_add(dt_here);
            let dur = if i + 1 < deltas.len() {
                deltas[i + 1].as_u64().unwrap_or(1).max(1)
            } else {
                end_time.saturating_sub(elapsed).max(1)
            };
            if let Some(node_id) = sample_val.as_exact_u64()
                && let Some(key) = id_to_key.get(&node_id)
            {
                *interval_weights.entry(key.clone()).or_insert(0) += dur;
            }
        }
    }

    if !interval_weights.is_empty() {
        for (key, w) in interval_weights {
            *profile_weights.entry(key).or_insert(0) += w;
        }
    } else {
        for (key, w) in hit_weights {
            *profile_weights.entry(key).or_insert(0) += w;
        }
    }
    Ok(())
}

/// Compile `ibc_bytes` with `emit_opts` to a temporary `.o` object file and extract exact
/// per-function `.text` symbol sizes via `nm -S --radix=d`, `llvm-nm`, or `objdump`.
pub fn measure_aot_object_text(
    ibc_bytes: &[u8],
    compile_opts: &CompileAotOptions,
    emit_opts: &EmitOptions,
) -> Result<MeasuredObjectText, String> {
    let c_src = emit_c_module_with_options(ibc_bytes, emit_opts)?;
    let (obj_path, _guard) = compile_c_to_object(&c_src, crate::fnv1a64(ibc_bytes), compile_opts)?;
    measure_object_symbols(&obj_path, &emit_opts.symbol_prefix)
}

fn try_nm_sizes(cmd: &str, args: &[&str], obj_path: &Path) -> Result<String, String> {
    let out = Command::new(cmd)
        .args(args)
        .arg(obj_path)
        .output()
        .map_err(|e| format!("{cmd}: {e}"))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!("{cmd} exited {}: {}", out.status, stderr.trim()));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn parse_nm_text_symbols(stdout: &str, symbol_prefix: &str) -> MeasuredObjectText {
    let fn_prefix = format!("{symbol_prefix}_fn_");
    let mut fn_sizes = BTreeMap::new();
    let mut other_text_bytes = 0u64;
    let mut total_text_bytes = 0u64;

    for line in stdout.lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        // Format: <addr> <size_dec> <type> <name>
        if parts.len() < 4 {
            continue;
        }
        let sym_type = parts[2];
        if sym_type != "t" && sym_type != "T" {
            continue;
        }
        let Ok(size) = parts[1].parse::<u64>() else {
            continue;
        };
        let raw_name = parts[3];
        let name = raw_name.strip_prefix('_').unwrap_or(raw_name);
        total_text_bytes = total_text_bytes.saturating_add(size);
        if let Some(rest) = raw_name
            .strip_prefix(&fn_prefix)
            .or_else(|| name.strip_prefix(&fn_prefix))
            && let Ok(id) = rest.parse::<u32>()
        {
            *fn_sizes.entry(id).or_insert(0) += size;
        } else {
            other_text_bytes = other_text_bytes.saturating_add(size);
        }
    }

    MeasuredObjectText {
        fn_sizes,
        other_text_bytes,
        total_text_bytes,
    }
}

fn parse_objdump_text_symbols(stdout: &str, symbol_prefix: &str) -> MeasuredObjectText {
    let fn_prefix = format!("{symbol_prefix}_fn_");
    let mut fn_sizes = BTreeMap::new();
    let mut other_text_bytes = 0u64;
    let mut total_text_bytes = 0u64;

    for line in stdout.lines() {
        // GNU/LLVM `objdump -t`: `<addr> <flags...> <section> <hex_size> <name>`
        if !line.contains(".text") && !line.contains("__text") {
            continue;
        }
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() < 5 {
            continue;
        }
        let raw_name = parts[parts.len() - 1];
        let size_hex = parts[parts.len() - 2];
        let Ok(size) = u64::from_str_radix(size_hex, 16) else {
            continue;
        };
        if size == 0 {
            continue;
        }
        let name = raw_name.strip_prefix('_').unwrap_or(raw_name);
        total_text_bytes = total_text_bytes.saturating_add(size);
        if let Some(rest) = raw_name
            .strip_prefix(&fn_prefix)
            .or_else(|| name.strip_prefix(&fn_prefix))
            && let Ok(id) = rest.parse::<u32>()
        {
            *fn_sizes.entry(id).or_insert(0) += size;
        } else {
            other_text_bytes = other_text_bytes.saturating_add(size);
        }
    }

    MeasuredObjectText {
        fn_sizes,
        other_text_bytes,
        total_text_bytes,
    }
}

fn parse_macho_text_section_bytes(size_stdout: &str) -> Option<u64> {
    for line in size_stdout.lines() {
        if line.contains("__text")
            && let Some((_, rhs)) = line.split_once(':')
            && let Some(tok) = rhs.split_whitespace().next()
            && let Ok(n) = tok.parse::<u64>()
        {
            return Some(n);
        }
    }
    None
}

fn parse_nm_macho_deltas(
    nm_stdout: &str,
    text_section_bytes: u64,
    symbol_prefix: &str,
) -> MeasuredObjectText {
    let fn_prefix = format!("{symbol_prefix}_fn_");
    let mut syms: Vec<(u64, &str)> = Vec::new();
    for line in nm_stdout.lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() < 3 {
            continue;
        }
        let kind = parts[1];
        if kind != "t" && kind != "T" {
            continue;
        }
        let raw_name = parts[2];
        if raw_name.starts_with("ltmp") || raw_name.starts_with("L") {
            continue;
        }
        let Ok(addr) = parts[0].parse::<u64>() else {
            continue;
        };
        if addr < text_section_bytes {
            syms.push((addr, raw_name));
        }
    }
    syms.sort_by_key(|(addr, _)| *addr);
    let mut fn_sizes = BTreeMap::new();
    let mut other_text_bytes = 0u64;
    let mut total_text_bytes = 0u64;
    for i in 0..syms.len() {
        let (addr, raw_name) = syms[i];
        let next_addr = syms
            .get(i + 1)
            .map(|(a, _)| *a)
            .unwrap_or(text_section_bytes);
        let size = next_addr.saturating_sub(addr);
        if size == 0 {
            continue;
        }
        let name = raw_name.strip_prefix('_').unwrap_or(raw_name);
        total_text_bytes = total_text_bytes.saturating_add(size);
        if let Some(rest) = raw_name
            .strip_prefix(&fn_prefix)
            .or_else(|| name.strip_prefix(&fn_prefix))
            && let Ok(id) = rest.parse::<u32>()
        {
            *fn_sizes.entry(id).or_insert(0) += size;
        } else {
            other_text_bytes = other_text_bytes.saturating_add(size);
        }
    }
    MeasuredObjectText {
        fn_sizes,
        other_text_bytes,
        total_text_bytes,
    }
}

/// Parse `.text` symbol sizes from an already-compiled ELF/Mach-O object file.
/// Falls back cleanly across `nm`, `llvm-nm`, `xcrun llvm-nm`, Mach-O `nm -n` + `size -m`, and `objdump -t`.
pub(crate) fn measure_object_symbols(
    obj_path: &Path,
    symbol_prefix: &str,
) -> Result<MeasuredObjectText, String> {
    let mut errors = Vec::new();
    for (cmd, args) in [
        ("nm", &["-S", "--radix=d"][..]),
        ("llvm-nm", &["-S", "--radix=d"][..]),
        ("xcrun", &["llvm-nm", "-S", "--radix=d"][..]),
    ] {
        match try_nm_sizes(cmd, args, obj_path) {
            Ok(stdout) => {
                let measured = parse_nm_text_symbols(&stdout, symbol_prefix);
                if measured.total_text_bytes > 0 {
                    return Ok(measured);
                }
                errors.push(format!("{cmd} reported 0 text bytes (likely Mach-O)"));
            }
            Err(e) => errors.push(e),
        }
    }
    // Mach-O object files have no per-symbol size field; derive sizes from sorted symbol
    // addresses bounded by the `(__TEXT, __text)` section size from `size -m`.
    if let (Ok(nm_out), Ok(size_out)) = (
        try_nm_sizes("nm", &["-n", "--radix=d"], obj_path),
        try_nm_sizes("size", &["-m"], obj_path),
    ) && let Some(text_bytes) = parse_macho_text_section_bytes(&size_out)
    {
        let measured = parse_nm_macho_deltas(&nm_out, text_bytes, symbol_prefix);
        if measured.total_text_bytes > 0 {
            return Ok(measured);
        }
    }
    for (cmd, args) in [
        ("objdump", &["-t"][..]),
        ("llvm-objdump", &["-t"][..]),
    ] {
        match try_nm_sizes(cmd, args, obj_path) {
            Ok(stdout) => {
                let measured = parse_objdump_text_symbols(&stdout, symbol_prefix);
                if measured.total_text_bytes > 0 {
                    return Ok(measured);
                }
                errors.push(format!("{cmd} reported 0 text bytes"));
            }
            Err(e) => errors.push(e),
        }
    }
    Err(format!(
        "failed to measure .text symbols on {} (tried nm, llvm-nm, xcrun llvm-nm, size -m, objdump): {}",
        obj_path.display(),
        errors.join("; ")
    ))
}

fn is_anonymous_raw_name(raw_name: &str, fn_id: u32, entry_func: u32) -> bool {
    raw_name == "<arrow>" || raw_name == "<anonymous>" || (raw_name.is_empty() && fn_id != entry_func)
}

fn normalize_fn_name(raw_name: &str, fn_id: u32, entry_func: u32) -> &str {
    match raw_name {
        "<script>" => "<module>",
        "<arrow>" | "" => {
            if fn_id == entry_func && raw_name.is_empty() {
                "<module>"
            } else {
                "<anonymous>"
            }
        }
        other => other,
    }
}

fn urls_match(profile_url: &str, module_source: Option<&str>) -> bool {
    if profile_url.is_empty() {
        return true;
    }
    let Some(sf) = module_source else {
        return true;
    };
    if sf.is_empty() || profile_url == sf {
        return true;
    }
    Path::new(profile_url).file_name() == Path::new(sf).file_name()
}

/// Match explicit manifest selectors and `.cpuprofile` `(name, url, lineNumber)` entries
/// against a module function, recording which explicit selectors matched.
#[allow(clippy::too_many_arguments)]
fn match_manifest_weight(
    manifest: &SelectionManifest,
    fn_id: u32,
    raw_name: &str,
    entry_func: u32,
    source_file: Option<&str>,
    fn_lines: &BTreeSet<i64>,
    matched_explicit: &mut BTreeSet<String>,
) -> u64 {
    let mut weight = 0u64;
    let normalized = normalize_fn_name(raw_name, fn_id, entry_func);
    let is_anon = is_anonymous_raw_name(raw_name, fn_id, entry_func);

    if let Some(&w) = manifest.weights.get(raw_name) {
        weight = weight.saturating_add(w);
        matched_explicit.insert(raw_name.to_owned());
    }
    let id_key = format!("fn#{fn_id}");
    if let Some(&w) = manifest.weights.get(&id_key) {
        weight = weight.saturating_add(w);
        matched_explicit.insert(id_key);
    }
    if normalized != raw_name
        && !is_anon
        && let Some(&w) = manifest.weights.get(normalized)
    {
        weight = weight.saturating_add(w);
        matched_explicit.insert(normalized.to_owned());
    }
    if fn_id == entry_func {
        for alias in ["<entry>", "<main>"] {
            if alias != raw_name
                && alias != normalized
                && let Some(&w) = manifest.weights.get(alias)
            {
                weight = weight.saturating_add(w);
                matched_explicit.insert(alias.to_owned());
            }
        }
    }

    // Match .cpuprofile entries keyed by (functionName, url, lineNumber).
    for (key, &w) in &manifest.profile_weights {
        let name_matches = if is_anon {
            key.name.is_empty() || key.name == "<arrow>" || key.name == "<anonymous>"
        } else {
            key.name == raw_name
                || key.name == normalized
                || (fn_id == entry_func && (key.name == "<script>" || key.name == "<module>"))
        };
        if !name_matches || !urls_match(&key.url, source_file) {
            continue;
        }
        if key.line_number >= 0 && !fn_lines.is_empty() {
            if fn_lines.contains(&key.line_number) {
                weight = weight.saturating_add(w);
            }
        } else if !is_anon {
            weight = weight.saturating_add(w);
        }
    }

    weight
}

/// Plan selective AOT compilation under an optional manifest and optional absolute `__TEXT`
/// budget (`text_budget_kb * 1024` bytes), measuring real compiled `.text` sizes so the
/// resulting `compile_mask` is guaranteed to stay strictly within budget (failing closed if
/// the minimal AOT object itself exceeds the cap or if any compiled symbol measures 0 bytes).
pub fn plan_selective_aot(
    ibc_bytes: &[u8],
    manifest: Option<&SelectionManifest>,
    text_budget_kb: Option<u64>,
    compile_opts: &CompileAotOptions,
    base_emit: &EmitOptions,
) -> Result<AotTextReport, String> {
    let view = verify_module_header(ibc_bytes).map_err(|e| e.to_string())?;
    let nf = view.header.num_functions as usize;
    let entry_func = view.header.entry_func;
    let source_file = view.debug_source_file();

    let mut fn_names = Vec::with_capacity(nf);
    let mut fn_code_lens = Vec::with_capacity(nf);
    let mut weights = vec![0u64; nf];
    let mut candidate_mask = vec![false; nf];
    let mut matched_explicit = BTreeSet::new();

    for id in 0..nf {
        let meta = view
            .function_meta(id as u32)
            .ok_or_else(|| format!("missing meta for fn#{id}"))?;
        let name = view
            .string_entry(meta.name_str)
            .map(|s| String::from_utf8_lossy(s.raw).into_owned())
            .unwrap_or_else(|| format!("fn_{id}"));
        let fa = crate::analyze::analyze_function(&view, id as u32)?;
        let eligible = crate::analyze::is_aot_eligible(&fa);
        if let Some(m) = manifest {
            let mut fn_lines = BTreeSet::new();
            if !m.profile_weights.is_empty() {
                if let Some((line1, _)) = view.lookup_line(id as u32, 0)
                    && line1 > 0
                {
                    fn_lines.insert((line1 - 1) as i64);
                }
                for inst in &fa.insts {
                    if let Some((line1, _)) = view.lookup_line(id as u32, inst.pc as u32)
                        && line1 > 0
                    {
                        fn_lines.insert((line1 - 1) as i64);
                    }
                }
            }
            let w = match_manifest_weight(
                m,
                id as u32,
                &name,
                entry_func,
                source_file.as_deref(),
                &fn_lines,
                &mut matched_explicit,
            );
            weights[id] = w;
            candidate_mask[id] = w > 0 && eligible;
        } else {
            // No manifest: all eligible functions are candidates; rank loops highest, then bytecode size.
            let loop_bonus = if fa.has_loops { 1_000_000u64 } else { 0u64 };
            weights[id] = loop_bonus + (meta.code_len as u64).max(1);
            candidate_mask[id] = eligible;
        }
        fn_code_lens.push(meta.code_len as u64);
        fn_names.push(name);
    }

    let unmatched_selectors: Vec<String> = manifest
        .map(|m| {
            m.weights
                .keys()
                .filter(|k| !matched_explicit.contains(*k))
                .cloned()
                .collect()
        })
        .unwrap_or_default();

    let budget_bytes = text_budget_kb.map(|kb| kb.saturating_mul(1024));
    // Pre-cap oversized candidate sets (e.g. 500-frame `.cpuprofile`s under a 128 KiB cap)
    // before the initial measurement compile using a conservative 4 B/bytecode-byte lower bound.
    if let Some(cap) = budget_bytes {
        let mut cands: Vec<usize> = (0..nf).filter(|&i| candidate_mask[i]).collect();
        if cands.len() > 48 {
            cands.sort_by(|&a, &b| weights[b].cmp(&weights[a]).then_with(|| a.cmp(&b)));
            let max_cands = ((cap / 2048) as usize).clamp(48, 256);
            let min_target = cap.saturating_mul(2);
            let mut trimmed = vec![false; nf];
            let mut accum_min = 0u64;
            for (kept, &id) in cands.iter().enumerate() {
                if kept >= max_cands || (kept >= 32 && accum_min >= min_target) {
                    break;
                }
                trimmed[id] = true;
                let est_min = fn_code_lens[id].saturating_mul(4).max(64);
                if est_min <= cap {
                    accum_min = accum_min.saturating_add(est_min);
                }
            }
            candidate_mask = trimmed;
        }
    }

    let mut cand_emit = base_emit.clone();
    cand_emit.compile_mask = Some(candidate_mask.clone());

    let cand_count = candidate_mask.iter().filter(|&&b| b).count();
    let measured_cand = if budget_bytes.is_some()
        && cand_count > 24
        && std::thread::available_parallelism().map_or(1, |n| n.get()) > 1
    {
        crate::measure_candidate_fn_sizes_parallel(
            ibc_bytes,
            compile_opts,
            &cand_emit,
            &candidate_mask,
            &fn_code_lens,
        )?
    } else {
        measure_aot_object_text(ibc_bytes, compile_opts, &cand_emit)?
    };
    for (id, &is_cand) in candidate_mask.iter().enumerate() {
        if is_cand {
            let sz = measured_cand.fn_sizes.get(&(id as u32)).copied().unwrap_or(0);
            if sz == 0 {
                return Err(format!(
                    "failed to measure non-zero .text size for compiled candidate fn#{id} (\"{}\")",
                    fn_names[id]
                ));
            }
        }
    }

    let mut final_mask = candidate_mask;
    let mut final_measured = measured_cand.clone();

    if let Some(cap) = budget_bytes
        && measured_cand.total_text_bytes > cap
    {
        // Rank candidates hottest-first (weight desc, fn_id asc) and greedily pack functions
        // that fit within `cap`, skipping oversized functions instead of aborting the prefix.
        let mut ranked: Vec<usize> = (0..nf).filter(|&i| final_mask[i]).collect();
        ranked.sort_by(|&a, &b| weights[b].cmp(&weights[a]).then_with(|| a.cmp(&b)));

        let pack_with_base = |base_other: u64| -> (Vec<bool>, Vec<usize>) {
            let mut packed = vec![false; nf];
            let mut used = base_other;
            let mut chosen_order = Vec::new();
            for &id in &ranked {
                let sz = measured_cand.fn_sizes.get(&(id as u32)).copied().unwrap_or(0);
                if used.saturating_add(sz) <= cap {
                    packed[id] = true;
                    used = used.saturating_add(sz);
                    chosen_order.push(id);
                }
            }
            (packed, chosen_order)
        };

        // Start from `base_other = 0` so inflated `other_text_bytes` from an all-candidates
        // trial object never falsely excludes a hot function; if the first exact measurement
        // exceeds `cap`, repack once against the measured `other_text_bytes` before shedding.
        let (mut packed, mut chosen_order) = pack_with_base(0);
        let mut repacked = false;

        // Measure the exact packed `.o` and shed lowest-priority functions if codegen/helpers pushed
        // actual total `.text` over the strict cap; fail closed if even 0 compiled functions exceed cap.
        loop {
            let mut pack_emit = base_emit.clone();
            pack_emit.compile_mask = Some(packed.clone());
            let m = measure_aot_object_text(ibc_bytes, compile_opts, &pack_emit)?;
            if m.total_text_bytes <= cap {
                final_mask = packed;
                final_measured = m;
                break;
            }
            if !repacked && m.other_text_bytes > 0 && m.other_text_bytes <= cap {
                repacked = true;
                let (next_packed, next_order) = pack_with_base(m.other_text_bytes);
                if next_packed != packed {
                    packed = next_packed;
                    chosen_order = next_order;
                    continue;
                }
            }
            let overshoot = m.total_text_bytes.saturating_sub(cap);
            let max_drop = chosen_order.len().div_ceil(2);
            let mut freed = 0u64;
            let mut dropped_count = 0usize;
            while freed < overshoot && dropped_count < max_drop {
                let Some(dropped) = chosen_order.pop() else {
                    break;
                };
                packed[dropped] = false;
                dropped_count += 1;
                freed = freed.saturating_add(
                    m.fn_sizes
                        .get(&(dropped as u32))
                        .copied()
                        .unwrap_or(1)
                        .max(1),
                );
            }
            if dropped_count == 0 {
                return Err(format!(
                    "AOT __TEXT budget exceeded: minimal AOT object requires {} bytes ({:.2} KiB), exceeding --aot-text-budget-kb {} ({} bytes)",
                    m.total_text_bytes,
                    m.total_text_bytes as f64 / 1024.0,
                    text_budget_kb.unwrap_or(0),
                    cap
                ));
            }
        }
    }

    let mut entries = Vec::with_capacity(nf);
    for id in 0..nf {
        let compiled = final_mask[id];
        let text_bytes = if compiled {
            let sz = final_measured.fn_sizes.get(&(id as u32)).copied().unwrap_or(0);
            if sz == 0 {
                return Err(format!(
                    "failed to measure non-zero .text size for final compiled fn#{id} (\"{}\")",
                    fn_names[id]
                ));
            }
            sz
        } else {
            0
        };
        entries.push(FnTextEntry {
            fn_id: id as u32,
            name: fn_names[id].clone(),
            compiled,
            weight: weights[id],
            text_bytes,
        });
    }

    Ok(AotTextReport {
        compile_mask: final_mask,
        entries,
        other_text_bytes: final_measured.other_text_bytes,
        total_text_bytes: final_measured.total_text_bytes,
        budget_bytes,
        unmatched_selectors,
    })
}

// ============================================================================
// Minimal zero-dependency RFC 8259 JSON parser for manifests & .cpuprofile
// ============================================================================

#[derive(Clone, Debug)]
enum JsonVal {
    Null,
    Bool,
    Num(f64),
    Str(String),
    Array(Vec<JsonVal>),
    Object(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s),
            _ => None,
        }
    }

    fn as_u64(&self) -> Option<u64> {
        match self {
            Self::Num(n) if n.is_finite() && *n >= 0.0 => Some(*n as u64),
            _ => None,
        }
    }

    fn as_exact_u64(&self) -> Option<u64> {
        match self {
            Self::Num(n) if n.is_finite() && *n >= 0.0 && n.fract() == 0.0 => Some(*n as u64),
            _ => None,
        }
    }

    fn as_exact_i64(&self) -> Option<i64> {
        match self {
            Self::Num(n) if n.is_finite() && n.fract() == 0.0 => Some(*n as i64),
            _ => None,
        }
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

fn parse_json(src: &str) -> Result<JsonVal, String> {
    let mut p = JsonParser {
        bytes: src.as_bytes(),
        pos: 0,
    };
    let v = p.parse_value()?;
    p.skip_ws();
    if p.pos != p.bytes.len() {
        return Err(format!("unexpected trailing bytes at offset {}", p.pos));
    }
    Ok(v)
}

impl JsonParser<'_> {
    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_value(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'{') => self.parse_object(),
            Some(b'[') => self.parse_array(),
            Some(b'"') => self.parse_string().map(JsonVal::Str),
            Some(b't') => {
                self.expect_lit(b"true")?;
                Ok(JsonVal::Bool)
            }
            Some(b'f') => {
                self.expect_lit(b"false")?;
                Ok(JsonVal::Bool)
            }
            Some(b'n') => {
                self.expect_lit(b"null")?;
                Ok(JsonVal::Null)
            }
            Some(b'-' | b'0'..=b'9') => self.parse_number(),
            Some(b) => Err(format!("unexpected byte '{}' at offset {}", b as char, self.pos)),
            None => Err("unexpected end of JSON input".to_owned()),
        }
    }

    fn expect_lit(&mut self, lit: &[u8]) -> Result<(), String> {
        if self.bytes.get(self.pos..self.pos + lit.len()) == Some(lit) {
            self.pos += lit.len();
            Ok(())
        } else {
            Err(format!("expected literal at offset {}", self.pos))
        }
    }

    fn parse_object(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '{'
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Object(map));
        }
        loop {
            self.skip_ws();
            if self.peek() != Some(b'"') {
                return Err(format!("expected object key string at offset {}", self.pos));
            }
            let key = self.parse_string()?;
            self.skip_ws();
            if self.peek() != Some(b':') {
                return Err(format!("expected ':' at offset {}", self.pos));
            }
            self.pos += 1;
            let val = self.parse_value()?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Object(map));
                }
                _ => return Err(format!("expected ',' or '}}' at offset {}", self.pos)),
            }
        }
    }

    fn parse_array(&mut self) -> Result<JsonVal, String> {
        self.pos += 1; // '['
        let mut arr = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Array(arr));
        }
        loop {
            let val = self.parse_value()?;
            arr.push(val);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Array(arr));
                }
                _ => return Err(format!("expected ',' or ']' at offset {}", self.pos)),
            }
        }
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.pos += 1; // opening '"'
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = *self
                        .bytes
                        .get(self.pos)
                        .ok_or("unterminated escape in JSON string")?;
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let hex = self
                                .bytes
                                .get(self.pos..self.pos + 4)
                                .ok_or("truncated \\u escape")?;
                            self.pos += 4;
                            let s = std::str::from_utf8(hex).map_err(|_| "invalid \\u hex")?;
                            let cp = u32::from_str_radix(s, 16)
                                .map_err(|_| "invalid \\u hex digit")?;
                            out.push(char::from_u32(cp).unwrap_or('\u{FFFD}'));
                        }
                        other => return Err(format!("invalid JSON escape '\\{}'", other as char)),
                    }
                }
                _ if b < 0x80 => out.push(b as char),
                _ => {
                    // Decode multi-byte UTF-8 sequence directly from slice.
                    let start = self.pos - 1;
                    let rest = std::str::from_utf8(&self.bytes[start..])
                        .map_err(|_| "invalid UTF-8 in JSON string")?;
                    let ch = rest.chars().next().ok_or("empty UTF-8 char")?;
                    out.push(ch);
                    self.pos = start + ch.len_utf8();
                }
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    fn parse_number(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        if self.peek() == Some(b'.') {
            self.pos += 1;
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| "invalid number utf8")?;
        let n = s
            .parse::<f64>()
            .map_err(|_| format!("invalid JSON number '{s}'"))?;
        Ok(JsonVal::Num(n))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_all_manifest_formats_and_cpuprofile() {
        // 1. Plain array
        let m1 = parse_selection_manifest(r#"["hotLoop", "dot"]"#).unwrap();
        assert!(m1.weights["hotLoop"] > m1.weights["dot"]);

        // 2. {"functions": [...]}
        let m2 = parse_selection_manifest(r#"{"functions": ["fnA", "fnB"]}"#).unwrap();
        assert!(m2.weights["fnA"] > m2.weights["fnB"]);

        // 3. {"hot": [{"name": ..., "weight": ...}]}
        let m3 = parse_selection_manifest(
            r#"{"hot": [{"name": "cold", "weight": 5}, {"name": "hot", "weight": 500}]}"#,
        )
        .unwrap();
        assert_eq!(m3.weights["hot"], 500);
        assert_eq!(m3.weights["cold"], 5);

        // 4. Chrome DevTools .cpuprofile with forward-interval durations and (name, url, line) keying
        let cpu = r#"{
            "nodes": [
                {"id": 1, "callFrame": {"functionName": "(root)", "url": "", "lineNumber": -1}, "hitCount": 0, "children": [2, 3, 4, 5, 6]},
                {"id": 2, "callFrame": {"functionName": "hotKernel", "url": "app.js", "lineNumber": 10}, "hitCount": 10},
                {"id": 3, "callFrame": {"functionName": "warmHelper", "url": "app.js", "lineNumber": 25}, "hitCount": 2},
                {"id": 4, "callFrame": {"functionName": "JSON.parse", "url": "[native]", "lineNumber": -1}, "hitCount": 50},
                {"id": 5, "callFrame": {"functionName": "<anonymous>", "url": "app.js", "lineNumber": 40}, "hitCount": 3},
                {"id": 6, "callFrame": {"functionName": "<anonymous>", "url": "app.js", "lineNumber": 55}, "hitCount": 1}
            ],
            "startTime": 0,
            "endTime": 10000,
            "samples": [2, 3, 2, 4, 5],
            "timeDeltas": [0, 3000, 1000, 4000, 1000]
        }"#;
        let m4 = parse_selection_manifest(cpu).unwrap();
        assert_eq!(m4.total_weight_for_name("hotKernel"), 7000);
        assert_eq!(m4.total_weight_for_name("warmHelper"), 1000);
        assert_eq!(m4.total_weight_for_name("JSON.parse"), 0);
        assert_eq!(m4.total_weight_for_name("(root)"), 0);
        // Distinct anonymous functions on different lines stay distinct in profile_weights!
        assert_eq!(
            m4.profile_weights.get(&ProfileFrameKey {
                name: "<anonymous>".to_owned(),
                url: "app.js".to_owned(),
                line_number: 40,
            }),
            Some(&1000)
        );
        assert!(
            !m4.profile_weights.contains_key(&ProfileFrameKey {
                name: "<anonymous>".to_owned(),
                url: "app.js".to_owned(),
                line_number: 55,
            })
        );

        // 5. Reject fractional function IDs and fractional weights
        assert!(parse_selection_manifest(r#"[1.5]"#).is_err());
        assert!(parse_selection_manifest(r#"{"hot": [{"name": "a", "weight": 1.5}]}"#).is_err());
    }
}
