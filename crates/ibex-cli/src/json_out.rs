//! Zero-dependency JSON formatting for `ibex3 --json` and `ibex3 --describe` envelopes.
//!
//! Keeps `ibex3`'s default mobile runtime binary free of `serde` / `serde_json`.
//!
//! @ref LLP 0014.001#24-hardened-ibex3--ibex3c-clis — zero-dep structured JSON output

use ibex_vm::inspect_hooks::ResolvedFrame;
use ibex_vm::{ConsoleLevel, HeapStats, RealmDescription, StopContext, ThrownReport};
use std::fmt::Write;

pub const MAX_CAPTURED_LOGS: usize = 512;
pub const MAX_CAPTURED_LOG_BYTES: usize = 256 * 1024;

#[derive(Clone, Debug)]
pub struct LogEntry {
    pub level: ConsoleLevel,
    pub message: String,
}

#[derive(Default)]
pub struct BoundedLogBuffer {
    pub entries: Vec<LogEntry>,
    pub bytes: usize,
    pub truncated: bool,
}

impl BoundedLogBuffer {
    pub fn push(&mut self, level: ConsoleLevel, msg: &str) {
        if self.entries.len() >= MAX_CAPTURED_LOGS || self.bytes >= MAX_CAPTURED_LOG_BYTES {
            self.truncated = true;
            return;
        }
        let rem = MAX_CAPTURED_LOG_BYTES - self.bytes;
        let stored = if msg.len() > rem {
            self.truncated = true;
            let mut cut = rem;
            while cut > 0 && !msg.is_char_boundary(cut) {
                cut -= 1;
            }
            msg[..cut].to_owned()
        } else {
            msg.to_owned()
        };
        self.bytes += stored.len();
        self.entries.push(LogEntry {
            level,
            message: stored,
        });
    }
}

pub enum CliErrorPayload {
    Simple {
        kind: &'static str,
        reason: &'static str,
        message: String,
    },
    Thrown(ThrownReport),
    Stop(StopContext),
}

pub struct JsonReport {
    pub ok: bool,
    pub exit_code: i32,
    pub result: Option<String>,
    pub error: Option<CliErrorPayload>,
    pub unhandled_rejections: Vec<ThrownReport>,
    pub unhandled_rejections_overflow: usize,
    pub logs: Vec<LogEntry>,
    pub logs_truncated: bool,
    pub fuel_spent: u64,
    pub boot_ms: f64,
    pub heap_charged_bytes: usize,
    pub max_heap_bytes: usize,
    pub heap_stats: Option<HeapStats>,
    pub realm: Option<RealmDescription>,
}

pub fn json_escape(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn push_opt_str(out: &mut String, val: Option<&str>) {
    match val {
        Some(s) => json_escape(out, s),
        None => out.push_str("null"),
    }
}

fn push_frames(out: &mut String, frames: &[ResolvedFrame]) {
    out.push('[');
    for (i, f) in frames.iter().rev().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"fn\":");
        json_escape(out, &f.fn_name);
        out.push_str(",\"file\":");
        json_escape(out, &f.source_file);
        let _ = write!(out, ",\"line\":{},\"col\":{}}}", f.line, f.col);
    }
    out.push(']');
}

fn push_thrown_obj(out: &mut String, kind: &str, r: &ThrownReport) {
    out.push_str("{\"kind\":");
    json_escape(out, kind);
    out.push_str(",\"summary\":");
    json_escape(out, &r.summary);
    out.push_str(",\"name\":");
    push_opt_str(out, r.name.as_deref());
    out.push_str(",\"message\":");
    push_opt_str(out, r.message.as_deref());
    out.push_str(",\"code\":");
    push_opt_str(out, r.code.as_deref());
    out.push_str(",\"cap\":");
    push_opt_str(out, r.cap_name.as_deref());
    out.push_str(",\"capReason\":");
    push_opt_str(out, r.cap_reason.as_deref());
    out.push_str(",\"stack\":");
    json_escape(out, &r.format_with_stack());
    out.push_str(",\"frames\":");
    push_frames(out, &r.vm_frames);
    out.push('}');
}

fn level_str(l: ConsoleLevel) -> &'static str {
    match l {
        ConsoleLevel::Log => "log",
        ConsoleLevel::Info => "info",
        ConsoleLevel::Warn => "warn",
        ConsoleLevel::Error => "error",
        ConsoleLevel::Debug => "debug",
    }
}

pub fn render_json_report(r: &JsonReport) -> String {
    let mut out = String::with_capacity(512);
    let _ = write!(out, "{{\"ok\":{},\"exitCode\":{},\"result\":", r.ok, r.exit_code);
    push_opt_str(&mut out, r.result.as_deref());

    out.push_str(",\"error\":");
    match &r.error {
        None => out.push_str("null"),
        Some(CliErrorPayload::Simple {
            kind,
            reason,
            message,
        }) => {
            out.push_str("{\"kind\":");
            json_escape(&mut out, kind);
            out.push_str(",\"reason\":");
            json_escape(&mut out, reason);
            out.push_str(",\"message\":");
            json_escape(&mut out, message);
            out.push('}');
        }
        Some(CliErrorPayload::Thrown(t)) => {
            let kind = if t.is_cap_denied() {
                "cap_denied"
            } else {
                "thrown"
            };
            push_thrown_obj(&mut out, kind, t);
        }
        Some(CliErrorPayload::Stop(s)) => {
            out.push_str("{\"kind\":\"stop\",\"reason\":");
            json_escape(&mut out, s.reason.as_str());
            out.push_str(",\"message\":");
            json_escape(&mut out, &s.format_summary());
            let _ = write!(out, ",\"heapCorrupt\":{},\"frames\":", s.heap_corrupt);
            push_frames(&mut out, &s.frames);
            out.push('}');
        }
    }

    out.push_str(",\"unhandledRejections\":[");
    for (i, ur) in r.unhandled_rejections.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_thrown_obj(&mut out, "unhandled_rejection", ur);
    }
    let _ = write!(
        out,
        "],\"unhandledRejectionsOverflow\":{},\"logs\":[",
        r.unhandled_rejections_overflow
    );
    for (i, log) in r.logs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"level\":");
        json_escape(&mut out, level_str(log.level));
        out.push_str(",\"message\":");
        json_escape(&mut out, &log.message);
        out.push('}');
    }
    let _ = write!(
        out,
        "],\"logsTruncated\":{},\"fuelSpent\":{},\"bootMs\":{:.3}",
        r.logs_truncated, r.fuel_spent, r.boot_ms
    );

    if let Some(ref hs) = r.heap_stats {
        let _ = write!(
            out,
            ",\"heap\":{{\"chargedBytes\":{},\"maxHeapBytes\":{},\"minorGcs\":{},\"majorGcs\":{}}}",
            r.heap_charged_bytes, r.max_heap_bytes, hs.minor_gc_count, hs.major_gc_count
        );
    }
    if let Some(ref desc) = r.realm {
        out.push_str(",\"realm\":{\"globals\":[");
        for (i, g) in desc.globals.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            json_escape(&mut out, g);
        }
        out.push_str("],\"runtimeProfiles\":[");
        for (i, p) in desc.runtime_profiles.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            json_escape(&mut out, p);
        }
        let _ = write!(
            out,
            "],\"lockedDown\":{},\"allowEval\":{},\"maxHeapBytes\":{},\"fuelRemaining\":{},\"maxCaps\":{},\"intlEnabled\":{}}}",
            desc.locked_down,
            desc.allow_eval,
            desc.max_heap_bytes,
            desc.fuel_remaining,
            desc.max_caps,
            desc.intl_enabled
        );
    }
    out.push('}');
    out
}

pub fn render_realm_human(desc: &RealmDescription) -> String {
    let profiles = if desc.runtime_profiles.is_empty() {
        "none".to_owned()
    } else {
        desc.runtime_profiles.join(", ")
    };
    format!(
        "ibex3 realm:\n  locked_down: {}\n  allow_eval: {}\n  intl_enabled: {}\n  max_heap_bytes: {}\n  max_caps: {}\n  runtime_profiles: {}\n  globals ({}): {}",
        desc.locked_down,
        desc.allow_eval,
        desc.intl_enabled,
        desc.max_heap_bytes,
        desc.max_caps,
        profiles,
        desc.globals.len(),
        desc.globals.join(", ")
    )
}
