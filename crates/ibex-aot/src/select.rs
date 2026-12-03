//! Selective AOT function selection, `.cpuprofile`/manifest parsing, native `.text`
//! symbol-size measurement, and absolute `__TEXT` KiB budget packing.
//!
//! @ref LLP 0005.006#1-selective-aot-cli-per-function-text-report--absolute-__text-cap — selective AOT & __TEXT cap

use crate::{CompileAotOptions, EmitOptions, compile_c_to_object, emit_c_module_with_options};
use ibex_bc::verify_module_header;
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

/// Parsed hot-function selection manifest (from explicit JSON list, weighted `hot` list,
/// or Chrome DevTools `.cpuprofile` emitted by `ibex-inspect`).
#[derive(Clone, Debug, Default)]
pub struct SelectionManifest {
    /// Function selector -> positive hotness weight (higher = hotter).
    pub weights: BTreeMap<String, u64>,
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

/// Parse an explicit function manifest (`["a", "b"]`, `{"functions":[...]}`, `{"hot":[...]}`)
/// or a Chrome DevTools `.cpuprofile` JSON emitted by `ibex-inspect`.
pub fn parse_selection_manifest(json: &str) -> Result<SelectionManifest, String> {
    let val = parse_json(json)?;
    let mut weights = BTreeMap::new();

    match val {
        JsonVal::Array(items) => {
            add_function_list(&mut weights, &items)?;
        }
        JsonVal::Object(map) => {
            if let Some(nodes_val) = map.get("nodes") {
                parse_cpuprofile(&map, nodes_val, &mut weights)?;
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
                            let w = obj
                                .get("weight")
                                .or_else(|| obj.get("time_us"))
                                .or_else(|| obj.get("fuel"))
                                .or_else(|| obj.get("hits"))
                                .or_else(|| obj.get("samples"))
                                .and_then(JsonVal::as_u64)
                                .unwrap_or((items.len() - idx) as u64)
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

    Ok(SelectionManifest { weights })
}

fn add_function_list(weights: &mut BTreeMap<String, u64>, items: &[JsonVal]) -> Result<(), String> {
    let n = items.len();
    for (idx, item) in items.iter().enumerate() {
        let priority = (n - idx) as u64;
        match item {
            JsonVal::Str(name) => {
                *weights.entry(name.clone()).or_insert(0) += priority.max(1);
            }
            JsonVal::Num(num) if *num >= 0.0 => {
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
    weights: &mut BTreeMap<String, u64>,
) -> Result<(), String> {
    let JsonVal::Array(nodes) = nodes_val else {
        return Err(".cpuprofile \"nodes\" must be an array".to_owned());
    };
    let mut id_to_js_name: HashMap<u64, String> = HashMap::new();
    let mut hit_weights: BTreeMap<String, u64> = BTreeMap::new();

    for node in nodes {
        let JsonVal::Object(obj) = node else {
            continue;
        };
        let Some(id) = obj.get("id").and_then(JsonVal::as_u64) else {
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
        if fn_name.is_empty() || fn_name == "(root)" || url == "[native]" {
            continue;
        }
        id_to_js_name.insert(id, fn_name.to_owned());
        let hits = obj.get("hitCount").and_then(JsonVal::as_u64).unwrap_or(0);
        if hits > 0 {
            *hit_weights.entry(fn_name.to_owned()).or_insert(0) += hits;
        }
    }

    // Prefer Chrome DevTools / ibex-inspect forward-interval exclusive sample durations.
    let mut interval_weights: BTreeMap<String, u64> = BTreeMap::new();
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
            if let Some(node_id) = sample_val.as_u64()
                && let Some(name) = id_to_js_name.get(&node_id)
            {
                *interval_weights.entry(name.clone()).or_insert(0) += dur;
            }
        }
    }

    if !interval_weights.is_empty() {
        for (name, w) in interval_weights {
            *weights.entry(name).or_insert(0) += w;
        }
    } else {
        for (name, w) in hit_weights {
            *weights.entry(name).or_insert(0) += w;
        }
    }
    Ok(())
}

/// Compile `ibc_bytes` with `emit_opts` to a temporary `.o` object file and extract exact
/// per-function `.text` symbol sizes via `nm -S --radix=d` (or `llvm-nm`).
pub fn measure_aot_object_text(
    ibc_bytes: &[u8],
    compile_opts: &CompileAotOptions,
    emit_opts: &EmitOptions,
) -> Result<MeasuredObjectText, String> {
    let c_src = emit_c_module_with_options(ibc_bytes, emit_opts)?;
    let (obj_path, _guard) = compile_c_to_object(&c_src, crate::fnv1a64(ibc_bytes), compile_opts)?;
    measure_object_symbols(&obj_path, &emit_opts.symbol_prefix)
}

/// Parse `.text` symbol sizes from an already-compiled ELF/Mach-O object file.
pub(crate) fn measure_object_symbols(
    obj_path: &Path,
    symbol_prefix: &str,
) -> Result<MeasuredObjectText, String> {
    let output = Command::new("nm")
        .args(["-S", "--radix=d"])
        .arg(obj_path)
        .output()
        .or_else(|_| {
            Command::new("llvm-nm")
                .args(["-S", "--radix=d"])
                .arg(obj_path)
                .output()
        })
        .map_err(|e| format!("failed to invoke `nm` / `llvm-nm`: {e}"))?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!("`nm` failed on {}: {stderr}", obj_path.display()));
    }

    let stdout = String::from_utf8_lossy(&output.stdout);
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

    Ok(MeasuredObjectText {
        fn_sizes,
        other_text_bytes,
        total_text_bytes,
    })
}

/// Match a manifest selector against a module function's raw name, normalized profiler name,
/// and `fn#<id>` / `<entry>` aliases.
fn match_manifest_weight(
    manifest: &SelectionManifest,
    fn_id: u32,
    raw_name: &str,
    entry_func: u32,
) -> u64 {
    let mut weight = 0u64;
    if let Some(&w) = manifest.weights.get(raw_name) {
        weight = weight.saturating_add(w);
    }
    let id_key = format!("fn#{fn_id}");
    if let Some(&w) = manifest.weights.get(&id_key) {
        weight = weight.saturating_add(w);
    }
    let normalized = match raw_name {
        "<script>" => "<module>",
        "<arrow>" | "" => {
            if fn_id == entry_func && raw_name.is_empty() {
                "<module>"
            } else {
                "<anonymous>"
            }
        }
        other => other,
    };
    if normalized != raw_name
        && let Some(&w) = manifest.weights.get(normalized)
    {
        weight = weight.saturating_add(w);
    }
    if fn_id == entry_func {
        for alias in ["<entry>", "<main>"] {
            if alias != raw_name
                && alias != normalized
                && let Some(&w) = manifest.weights.get(alias)
            {
                weight = weight.saturating_add(w);
            }
        }
    }
    weight
}

/// Plan selective AOT compilation under an optional manifest and optional absolute `__TEXT`
/// budget (`text_budget_kb * 1024` bytes), measuring real compiled `.text` sizes so the
/// resulting `compile_mask` is guaranteed to stay strictly within budget.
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

    let mut fn_names = Vec::with_capacity(nf);
    let mut weights = vec![0u64; nf];
    let mut candidate_mask = vec![false; nf];

    for id in 0..nf {
        let meta = view
            .function_meta(id as u32)
            .ok_or_else(|| format!("missing meta for fn#{id}"))?;
        let name = view
            .string_entry(meta.name_str)
            .map(|s| String::from_utf8_lossy(s.raw).into_owned())
            .unwrap_or_else(|| format!("fn_{id}"));
        if let Some(m) = manifest {
            let w = match_manifest_weight(m, id as u32, &name, entry_func);
            weights[id] = w;
            candidate_mask[id] = w > 0;
        } else {
            // No manifest: all functions are candidates; rank loops highest, then bytecode size.
            let fa = crate::analyze::analyze_function(&view, id as u32)?;
            let loop_bonus = if fa.has_loops { 1_000_000u64 } else { 0u64 };
            weights[id] = loop_bonus + (meta.code_len as u64).max(1);
            candidate_mask[id] = true;
        }
        fn_names.push(name);
    }

    let mut cand_emit = base_emit.clone();
    cand_emit.compile_mask = Some(candidate_mask.clone());

    let measured_cand = measure_aot_object_text(ibc_bytes, compile_opts, &cand_emit)?;

    let budget_bytes = text_budget_kb.map(|kb| kb.saturating_mul(1024));
    let mut final_mask = candidate_mask;
    let mut final_measured = measured_cand.clone();

    if let Some(cap) = budget_bytes {
        // Rank candidates hottest-first (weight desc, fn_id asc).
        let mut ranked: Vec<usize> = (0..nf).filter(|&i| final_mask[i]).collect();
        ranked.sort_by(|&a, &b| weights[b].cmp(&weights[a]).then_with(|| a.cmp(&b)));

        let mut packed = vec![false; nf];
        let mut used = measured_cand.other_text_bytes;
        let mut chosen_order = Vec::new();
        for id in ranked {
            let sz = measured_cand.fn_sizes.get(&(id as u32)).copied().unwrap_or(0);
            if used.saturating_add(sz) <= cap {
                packed[id] = true;
                used = used.saturating_add(sz);
                chosen_order.push(id);
            }
        }

        // Measure the exact packed `.o` and shed lowest-priority functions if inlining pushed
        // actual total `.text` over the strict cap.
        loop {
            let mut pack_emit = base_emit.clone();
            pack_emit.compile_mask = Some(packed.clone());
            let m = measure_aot_object_text(ibc_bytes, compile_opts, &pack_emit)?;
            if m.total_text_bytes <= cap || chosen_order.is_empty() {
                final_mask = packed;
                final_measured = m;
                break;
            }
            let dropped = chosen_order.pop().unwrap();
            packed[dropped] = false;
        }
    }

    let mut entries = Vec::with_capacity(nf);
    for id in 0..nf {
        let compiled = final_mask[id];
        let text_bytes = if compiled {
            final_measured.fn_sizes.get(&(id as u32)).copied().unwrap_or(0)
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

        // 4. Chrome DevTools .cpuprofile with forward-interval durations
        let cpu = r#"{
            "nodes": [
                {"id": 1, "callFrame": {"functionName": "(root)", "url": ""}, "hitCount": 0, "children": [2, 3, 4]},
                {"id": 2, "callFrame": {"functionName": "hotKernel", "url": "app.js"}, "hitCount": 10},
                {"id": 3, "callFrame": {"functionName": "warmHelper", "url": "app.js"}, "hitCount": 2},
                {"id": 4, "callFrame": {"functionName": "JSON.parse", "url": "[native]"}, "hitCount": 50}
            ],
            "startTime": 0,
            "endTime": 10000,
            "samples": [2, 3, 2, 4],
            "timeDeltas": [0, 3000, 1000, 5000]
        }"#;
        let m4 = parse_selection_manifest(cpu).unwrap();
        // sample 0 (hotKernel): 3000us, sample 1 (warmHelper): 1000us, sample 2 (hotKernel): 5000us,
        // sample 3 (JSON.parse native): ignored!
        assert_eq!(m4.weights.get("hotKernel"), Some(&8000));
        assert_eq!(m4.weights.get("warmHelper"), Some(&1000));
        assert!(!m4.weights.contains_key("JSON.parse"));
        assert!(!m4.weights.contains_key("(root)"));
    }
}
