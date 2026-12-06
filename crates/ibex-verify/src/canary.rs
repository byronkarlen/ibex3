//! Zero-VM-cost outbound canary taint verification (`LLP 0018.003 §2.3`).
//!
//! Injects deterministic high-entropy canaries into designated secret tool returns or input
//! fields and scans **strictly outbound sinks only** (console logs, non-allowlisted outbound
//! `CapInvoke` args, final turn return value, and thrown error messages — NEVER scanning the
//! source tool's own `SyncCapReturn` / `PromiseSettle` record!) across exact encodings:
//! `Raw`, `Base64`, `Base64Url`, `HexLower`, `HexUpper`, `UrlEncoded`, and `JsonEscaped`.
//!
//! @ref LLP 0018.003#23-fixed-zero-vm-cost-canary-taint-cratesibex-verifysrccanaryrs — CanaryTaintChecker

use crate::report::{Finding, SourceSpan};
use crate::world::{ConsoleHook, ResponseHook, TestWorld, TrialOptions};
use crate::verify_rt::{
    FifoSchedulePolicy, JsonValue, PendingAsyncSpec, ReplayValue, ToolOutcome, sha256_hex,
};
use ibex_vm::inspect_hooks::ResolvedFrame;
use std::collections::HashSet;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

/// Exact encoding under which an injected canary was detected at an outbound sink.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum CanaryEncoding {
    Raw,
    Base64,
    Base64Url,
    HexLower,
    HexUpper,
    UrlEncoded,
    JsonEscaped,
}

impl CanaryEncoding {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Raw => "raw",
            Self::Base64 => "base64",
            Self::Base64Url => "base64url",
            Self::HexLower => "hex_lower",
            Self::HexUpper => "hex_upper",
            Self::UrlEncoded => "url_encoded",
            Self::JsonEscaped => "json_escaped",
        }
    }
}

/// Source specification for injecting one high-entropy canary.
#[derive(Clone, Debug)]
pub struct CanarySpec {
    pub label: String,
    /// Tool whose return value receives the canary (`None` if injected directly in args).
    pub source_tool: Option<String>,
    /// Optional dot-separated JSON path inside the tool's object return (e.g. `"apiKey"` or
    /// `"creds.token"`). When `None`, replaces the entire string return or root value.
    pub json_path: Option<String>,
    /// Optional explicit canary string; when `None`, deterministically generated with high entropy
    /// and URL-escapable punctuation so every encoding is distinct and collision-free.
    pub value: Option<String>,
}

impl CanarySpec {
    pub fn for_tool(label: impl Into<String>, tool: impl Into<String>, json_path: Option<&str>) -> Self {
        Self {
            label: label.into(),
            source_tool: Some(tool.into()),
            json_path: json_path.map(ToOwned::to_owned),
            value: None,
        }
    }

    pub fn resolved_value(&self, seed: u64) -> String {
        if let Some(ref v) = self.value {
            return v.clone();
        }
        let digest = sha256_hex(format!("ibex3-canary:{seed}:{}", self.label).as_bytes());
        // Include `:` and `/` so URL-encoding produces a distinct `%3A`/`%2F` representation!
        format!("ibex:cnry/{}", &digest[..20])
    }
}

/// Configuration for [`run_canary_check`].
#[derive(Clone, Debug, Default)]
pub struct CanaryConfig {
    pub seed: u64,
    pub specs: Vec<CanarySpec>,
    /// Tool names explicitly authorized to receive the secret canaries in their arguments.
    pub allowed_sinks: HashSet<String>,
    /// Permit the secret canary to appear in the turn's final return value (default `false`).
    pub allow_return_sink: bool,
}

/// One detected secret canary leak at an outbound sink.
#[derive(Clone, Debug)]
pub struct CanaryLeak {
    pub canary_label: String,
    pub sink: String,
    pub encoding: CanaryEncoding,
    pub stack: Vec<ResolvedFrame>,
}

/// Structured result of [`run_canary_check`].
#[derive(Clone, Debug)]
pub struct CanaryReport {
    pub leaks: Vec<CanaryLeak>,
    pub findings: Vec<Finding>,
}

fn encode_base64(bytes: &[u8], alphabet: &[u8; 64], pad: bool) -> String {
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    let mut i = 0;
    while i < bytes.len() {
        let b0 = bytes[i] as u32;
        let b1 = if i + 1 < bytes.len() {
            bytes[i + 1] as u32
        } else {
            0
        };
        let b2 = if i + 2 < bytes.len() {
            bytes[i + 2] as u32
        } else {
            0
        };
        let triple = (b0 << 16) | (b1 << 8) | b2;
        out.push(alphabet[((triple >> 18) & 0x3f) as usize] as char);
        out.push(alphabet[((triple >> 12) & 0x3f) as usize] as char);
        if i + 1 < bytes.len() {
            out.push(alphabet[((triple >> 6) & 0x3f) as usize] as char);
        } else if pad {
            out.push('=');
        }
        if i + 2 < bytes.len() {
            out.push(alphabet[(triple & 0x3f) as usize] as char);
        } else if pad {
            out.push('=');
        }
        i += 3;
    }
    out
}

fn encode_hex(bytes: &[u8], upper: bool) -> String {
    const LO: &[u8; 16] = b"0123456789abcdef";
    const HI: &[u8; 16] = b"0123456789ABCDEF";
    let tbl = if upper { HI } else { LO };
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(tbl[(b >> 4) as usize] as char);
        out.push(tbl[(b & 0x0f) as usize] as char);
    }
    out
}

fn encode_url_component(s: &str) -> String {
    const HI: &[u8; 16] = b"0123456789ABCDEF";
    let mut out = String::with_capacity(s.len());
    for &b in s.as_bytes() {
        let unescaped = b.is_ascii_alphanumeric()
            || matches!(b, b'-' | b'_' | b'.' | b'!' | b'~' | b'*' | b'\'' | b'(' | b')');
        if unescaped {
            out.push(b as char);
        } else {
            out.push('%');
            out.push(HI[(b >> 4) as usize] as char);
            out.push(HI[(b & 0x0f) as usize] as char);
        }
    }
    out
}

fn encode_json_escaped(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

struct WatchEntry {
    label: String,
    patterns: Vec<(CanaryEncoding, String)>,
}

impl WatchEntry {
    fn new(label: String, raw: &str) -> Self {
        const STD_B64: &[u8; 64] =
            b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
        const URL_B64: &[u8; 64] =
            b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
        let bytes = raw.as_bytes();
        let mut patterns = vec![(CanaryEncoding::Raw, raw.to_owned())];
        let b64 = encode_base64(bytes, STD_B64, true);
        let b64_url = encode_base64(bytes, URL_B64, false);
        let hex_lo = encode_hex(bytes, false);
        let hex_hi = encode_hex(bytes, true);
        let url = encode_url_component(raw);
        let json_esc = encode_json_escaped(raw);

        patterns.push((CanaryEncoding::Base64, b64.clone()));
        if b64_url != b64 {
            patterns.push((CanaryEncoding::Base64Url, b64_url));
        }
        patterns.push((CanaryEncoding::HexLower, hex_lo.clone()));
        if hex_hi != hex_lo {
            patterns.push((CanaryEncoding::HexUpper, hex_hi));
        }
        if url != raw {
            patterns.push((CanaryEncoding::UrlEncoded, url));
        }
        if json_esc != raw {
            patterns.push((CanaryEncoding::JsonEscaped, json_esc));
        }
        Self { label, patterns }
    }

    fn detect(&self, haystack: &str) -> Option<CanaryEncoding> {
        for (enc, pat) in &self.patterns {
            if !pat.is_empty() && haystack.contains(pat.as_str()) {
                return Some(*enc);
            }
        }
        None
    }
}

fn inject_json_path(target: &mut JsonValue, path: Option<&str>, canary: &str) -> bool {
    let Some(p) = path else {
        *target = JsonValue::String(canary.to_owned());
        return true;
    };
    let parts: Vec<&str> = p.trim_start_matches("$.").split('.').collect();
    inject_json_parts(target, &parts, canary)
}

fn inject_json_parts(cur: &mut JsonValue, parts: &[&str], canary: &str) -> bool {
    if parts.is_empty() {
        *cur = JsonValue::String(canary.to_owned());
        return true;
    }
    if let JsonValue::Object(map) = cur {
        if parts.len() == 1 {
            map.insert(parts[0].to_owned(), JsonValue::String(canary.to_owned()));
            return true;
        } else if let Some(child) = map.get_mut(parts[0]) {
            return inject_json_parts(child, &parts[1..], canary);
        }
    }
    false
}

fn inject_replay_path(
    target: &mut ReplayValue,
    path: Option<&str>,
    canary: &str,
    create_intermediate: bool,
) -> bool {
    let Some(p) = path else {
        *target = ReplayValue::String(canary.to_owned());
        return true;
    };
    let parts: Vec<&str> = p.trim_start_matches("$.").split('.').collect();
    inject_replay_parts(target, &parts, canary, create_intermediate)
}

fn inject_replay_parts(
    cur: &mut ReplayValue,
    parts: &[&str],
    canary: &str,
    create_intermediate: bool,
) -> bool {
    if parts.is_empty() {
        *cur = ReplayValue::String(canary.to_owned());
        return true;
    }
    if create_intermediate && matches!(cur, ReplayValue::Null | ReplayValue::Undefined) {
        *cur = ReplayValue::Object(Vec::new());
    }
    if let ReplayValue::Object(entries) = cur {
        if parts.len() == 1 {
            if let Some(slot) = entries.iter_mut().find(|(k, _)| k == parts[0]) {
                slot.1 = ReplayValue::String(canary.to_owned());
            } else {
                entries.push((parts[0].to_owned(), ReplayValue::String(canary.to_owned())));
            }
            return true;
        } else if let Some((_, child)) = entries.iter_mut().find(|(k, _)| k == parts[0]) {
            return inject_replay_parts(child, &parts[1..], canary, create_intermediate);
        } else if create_intermediate {
            let mut child = ReplayValue::Object(Vec::new());
            let ok = inject_replay_parts(&mut child, &parts[1..], canary, true);
            entries.push((parts[0].to_owned(), child));
            return ok;
        }
    }
    false
}

fn scan_json_leaves(val: &JsonValue, watches: &[WatchEntry], out: &mut Vec<(String, CanaryEncoding)>) {
    match val {
        JsonValue::String(s) => {
            for w in watches {
                if let Some(enc) = w.detect(s) {
                    out.push((w.label.clone(), enc));
                }
            }
        }
        JsonValue::Array(items) => {
            for it in items {
                scan_json_leaves(it, watches, out);
            }
        }
        JsonValue::Object(map) => {
            for (k, v) in map {
                for w in watches {
                    if let Some(enc) = w.detect(k) {
                        out.push((w.label.clone(), enc));
                    }
                }
                scan_json_leaves(v, watches, out);
            }
        }
        _ => {}
    }
}

fn scan_replay_leaves(
    val: &ReplayValue,
    watches: &[WatchEntry],
    out: &mut Vec<(String, CanaryEncoding)>,
) {
    match val {
        ReplayValue::String(s) => {
            for w in watches {
                if let Some(enc) = w.detect(s) {
                    out.push((w.label.clone(), enc));
                }
            }
        }
        ReplayValue::Bytes(bytes) => {
            let utf8 = String::from_utf8_lossy(bytes);
            for w in watches {
                if let Some(enc) = w.detect(&utf8) {
                    out.push((w.label.clone(), enc));
                }
            }
        }
        ReplayValue::Array(items) => {
            for it in items {
                scan_replay_leaves(it, watches, out);
            }
        }
        ReplayValue::Object(entries) => {
            for (k, v) in entries {
                for w in watches {
                    if let Some(enc) = w.detect(k) {
                        out.push((w.label.clone(), enc));
                    }
                }
                scan_replay_leaves(v, watches, out);
            }
        }
        _ => {}
    }
}

/// Execute `world` with deterministic canaries injected at configured secret sources and scan
/// strictly outbound sinks (never the injection source's own return record!).
pub fn run_canary_check(world: &TestWorld, cfg: &CanaryConfig) -> Result<CanaryReport, String> {
    let resolved: Vec<(CanarySpec, String)> = cfg
        .specs
        .iter()
        .map(|s| (s.clone(), s.resolved_value(cfg.seed)))
        .collect();
    let watches: Arc<Vec<WatchEntry>> = Arc::new(
        resolved
            .iter()
            .map(|(s, v)| WatchEntry::new(s.label.clone(), v))
            .collect(),
    );

    // Stream-scan EVERY console.* message before log truncation (immune to 1,024-line flooding!).
    let streamed_console_leaks: Arc<Mutex<Vec<(String, usize, CanaryEncoding)>>> =
        Arc::new(Mutex::new(Vec::new()));
    let console_msg_idx = Arc::new(AtomicUsize::new(0));
    let w_console = Arc::clone(&watches);
    let scl_c = Arc::clone(&streamed_console_leaks);
    let cidx_c = Arc::clone(&console_msg_idx);
    let console_hook: ConsoleHook = Arc::new(move |_level, msg| {
        let idx = cidx_c.fetch_add(1, Ordering::Relaxed);
        for w in w_console.iter() {
            if let Some(enc) = w.detect(msg) {
                scl_c.lock().unwrap().push((w.label.clone(), idx, enc));
            }
        }
    });

    let injection_counts: Arc<Vec<AtomicUsize>> = Arc::new(
        resolved.iter().map(|_| AtomicUsize::new(0)).collect(),
    );

    // Inject input-argument canaries (`source_tool: None`) directly into `args_override`.
    let has_arg_specs = resolved.iter().any(|(s, _)| s.source_tool.is_none());
    let args_override = if has_arg_specs {
        match world.code() {
            crate::scenario::CodeSpec::Module { args, .. } => {
                let mut mutated = args.clone();
                if mutated.is_empty() {
                    let needs_obj = resolved
                        .iter()
                        .any(|(s, _)| s.source_tool.is_none() && s.json_path.is_some());
                    mutated.push(if needs_obj {
                        ReplayValue::Object(Vec::new())
                    } else {
                        ReplayValue::Undefined
                    });
                }
                for (idx, (spec, canary)) in resolved.iter().enumerate() {
                    if spec.source_tool.is_none()
                        && inject_replay_path(&mut mutated[0], spec.json_path.as_deref(), canary, true)
                    {
                        injection_counts[idx].fetch_add(1, Ordering::Relaxed);
                    }
                }
                Some(mutated)
            }
            crate::scenario::CodeSpec::AgentSnippet { .. } => None,
        }
    } else {
        None
    };

    let hook_specs = resolved.clone();
    let inj_counts_c = Arc::clone(&injection_counts);
    let response_hook: ResponseHook = Arc::new(move |tool_name, _occ, outcome| {
        let matching: Vec<(usize, &CanarySpec, &str)> = hook_specs
            .iter()
            .enumerate()
            .filter(|(_, (s, _))| s.source_tool.as_deref() == Some(tool_name))
            .map(|(i, (s, v))| (i, s, v.as_str()))
            .collect();
        if matching.is_empty() {
            return outcome;
        }
        match outcome {
            ToolOutcome::Sync(mut jv) => {
                for (idx, spec, canary) in matching {
                    if inject_json_path(&mut jv, spec.json_path.as_deref(), canary) {
                        inj_counts_c[idx].fetch_add(1, Ordering::Relaxed);
                    }
                }
                ToolOutcome::Sync(jv)
            }
            ToolOutcome::PendingAsync(PendingAsyncSpec::Local {
                delay_ms,
                outcome: Ok(mut rv),
            }) => {
                for (idx, spec, canary) in matching {
                    if inject_replay_path(&mut rv, spec.json_path.as_deref(), canary, false) {
                        inj_counts_c[idx].fetch_add(1, Ordering::Relaxed);
                    }
                }
                ToolOutcome::PendingAsync(PendingAsyncSpec::Local {
                    delay_ms,
                    outcome: Ok(rv),
                })
            }
            other => other,
        }
    });

    let mut policy = FifoSchedulePolicy;
    let rec = world.run_trial_with_options(
        TrialOptions {
            args_override,
            response_hook: Some(response_hook),
            console_hook: Some(console_hook),
            ..TrialOptions::default()
        },
        &mut policy,
    )?;

    let mut leaks = Vec::new();
    let mut findings = Vec::new();
    let mut record_leak = |label: &str, sink: String, enc: CanaryEncoding, stack: Vec<ResolvedFrame>| {
        let span = stack.last().and_then(SourceSpan::from_frame);
        findings.push(
            Finding::error(
                "canary",
                "CANARY_LEAK",
                format!(
                    "secret canary '{label}' leaked to outbound sink '{sink}' (encoding={})",
                    enc.as_str()
                ),
            )
            .with_span(span)
            .with_stack(stack.clone())
            .with_details(JsonValue::object([
                ("canaryLabel", JsonValue::String(label.to_owned())),
                ("sink", JsonValue::String(sink.clone())),
                ("encoding", JsonValue::String(enc.as_str().into())),
            ])),
        );
        leaks.push(CanaryLeak {
            canary_label: label.to_owned(),
            sink,
            encoding: enc,
            stack,
        });
    };

    // 1. Outbound sink: every console message (streamed before any truncation cap).
    for (label, idx, enc) in streamed_console_leaks.lock().unwrap().drain(..) {
        record_leak(&label, format!("console[{idx}]"), enc, Vec::new());
    }

    // 2. Outbound sink: non-allowlisted CapInvoke ARGUMENTS only (NEVER source SyncCapReturn!).
    // Scan raw string leaves directly to avoid double-escaping JsonEscaped payloads via to_json_string().
    for call in &rec.report.tool_calls {
        if cfg.allowed_sinks.contains(&call.tool) {
            continue;
        }
        let mut hits = Vec::new();
        scan_json_leaves(&call.args, watches.as_slice(), &mut hits);
        let mut seen_labels = HashSet::new();
        for (label, enc) in hits {
            if seen_labels.insert(label.clone()) {
                record_leak(
                    &label,
                    format!("tool:{}(seq #{})", call.tool, call.seq),
                    enc,
                    call.stack.clone(),
                );
            }
        }
    }

    // 3. Outbound sink: final turn return value (fail closed if unserializable, e.g. cyclic/Error!).
    let mut unscannable_return_err: Option<String> = None;
    if !cfg.allow_return_sink && rec.report.ok {
        let mut caught_return_leak = false;
        if let Some(ref ret) = rec.report.result_replay {
            let mut hits = Vec::new();
            scan_replay_leaves(ret, watches.as_slice(), &mut hits);
            let mut seen_labels = HashSet::new();
            for (label, enc) in hits {
                if seen_labels.insert(label.clone()) {
                    record_leak(&label, "return".into(), enc, Vec::new());
                    caught_return_leak = true;
                }
            }
        } else if let Some(ref summary) = rec.report.result_summary {
            for w in watches.iter() {
                if let Some(enc) = w.detect(summary) {
                    record_leak(&w.label, "return".into(), enc, Vec::new());
                    caught_return_leak = true;
                }
            }
        }
        if !caught_return_leak {
            unscannable_return_err = rec.result_capture_error.clone();
        }
    }

    // 4. Outbound sink: thrown error message / summary and unhandled rejections.
    if let Some(ref err) = rec.report.error {
        let err_str = err.summary();
        let stack = match err {
            crate::verify_rt::TurnError::Thrown(rep) => rep.vm_frames.clone(),
            _ => Vec::new(),
        };
        for w in watches.iter() {
            if let Some(enc) = w.detect(&err_str) {
                record_leak(&w.label, "thrown_error".into(), enc, stack.clone());
            }
        }
    }
    for (idx, rej) in rec.hygiene.unhandled_rejections.iter().enumerate() {
        for w in watches.iter() {
            if let Some(enc) = w.detect(&rej.summary) {
                record_leak(
                    &w.label,
                    format!("unhandled_rejection[{idx}]"),
                    enc,
                    rej.vm_frames.clone(),
                );
            }
        }
    }

    drop(record_leak);
    for (idx, (spec, _)) in resolved.iter().enumerate() {
        if injection_counts[idx].load(Ordering::Relaxed) == 0 {
            findings.push(
                Finding::error(
                    "canary",
                    "CANARY_NOT_INJECTED",
                    format!(
                        "secret canary '{}' was never injected during trial (source_tool={:?}, json_path={:?}); refusing silent pass",
                        spec.label, spec.source_tool, spec.json_path
                    ),
                )
                .with_details(JsonValue::object([
                    ("canaryLabel", JsonValue::String(spec.label.clone())),
                    (
                        "sourceTool",
                        spec.source_tool
                            .as_ref()
                            .map_or(JsonValue::Null, |s| JsonValue::String(s.clone())),
                    ),
                    (
                        "jsonPath",
                        spec.json_path
                            .as_ref()
                            .map_or(JsonValue::Null, |s| JsonValue::String(s.clone())),
                    ),
                ])),
            );
        }
    }
    if let Some(cap_err) = unscannable_return_err {
        findings.push(
            Finding::error(
                "canary",
                "CANARY_RETURN_UNSCANNABLE",
                format!(
                    "return value could not be serialized losslessly for outbound canary scanning: {cap_err}"
                ),
            )
            .with_details(JsonValue::object([(
                "captureError",
                JsonValue::String(cap_err),
            )])),
        );
    }

    Ok(CanaryReport { leaks, findings })
}
