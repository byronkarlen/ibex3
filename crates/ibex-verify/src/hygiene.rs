//! Quiescence & turn-hygiene checker (`LLP 0018.001 §2.2`).
//!
//! Audits every completed turn for hung promises (with unwrapped user `async function` frames),
//! unhandled rejections, leaked virtual timers, leaked `CapTable` slots, leaked `ibex-seam`
//! `HandleTable` entries, and unexpected `globalThis` mutations.
//!
//! @ref LLP 0018.001#22-quiescence--turn-hygiene-checker-cratesibex-verifysrchygieners — QuiescenceChecker & hygiene findings

use crate::report::{Finding, Severity, SourceSpan};
use crate::world::TurnRecord;
use crate::verify_rt::JsonValue;
use std::collections::HashSet;

/// Configuration governing [`check_quiescence`].
#[derive(Clone, Debug)]
pub struct HygieneConfig {
    /// Permit non-top-level pending `Promise` cells to remain rooted at turn end (default `false`).
    pub allow_pending_promises: bool,
    /// Permit pending `setTimeout`/`setInterval` virtual timers at turn end (default `false`).
    pub allow_timers: bool,
    /// Severity emitted when guest code adds unexpected own enumerable `globalThis` properties.
    pub global_pollution_severity: Severity,
    /// Explicit global property names permitted to be added by the guest turn.
    pub allowed_globals: Vec<String>,
}

impl Default for HygieneConfig {
    fn default() -> Self {
        Self {
            allow_pending_promises: false,
            allow_timers: false,
            global_pollution_severity: Severity::Warning,
            allowed_globals: Vec::new(),
        }
    }
}

/// Audit one completed [`TurnRecord`] for turn-hygiene and quiescence violations.
pub fn check_quiescence(record: &TurnRecord, cfg: &HygieneConfig) -> Vec<Finding> {
    check_quiescence_with_handles(record, cfg, 0)
}

/// Audit one completed [`TurnRecord`] plus an optional live-handle delta from an attached
/// `ibex_seam::HandleTable`.
pub fn check_quiescence_with_handles(
    record: &TurnRecord,
    cfg: &HygieneConfig,
    leaked_handle_delta: usize,
) -> Vec<Finding> {
    let mut findings = Vec::new();
    let h = &record.hygiene;

    // 1. Hung top-level turn promise or unexpected rooted pending promises.
    if h.hung_top_level_promise
        || (!cfg.allow_pending_promises
            && (h.pending_promises.pending_count > 0 || h.pending_host_promises > 0))
    {
        let frames = h.pending_promises.reaction_frames.clone();
        let reaction_labels: Vec<JsonValue> = frames
            .iter()
            .map(|f| {
                JsonValue::String(if f.source_file.is_empty() {
                    f.fn_name.clone()
                } else {
                    format!("{} ({}:{}:{})", f.fn_name, f.source_file, f.line, f.col)
                })
            })
            .collect();
        let msg = if h.hung_top_level_promise {
            if let Some(first) = frames.first() {
                format!(
                    "top-level async turn promise hung pending after quiescence (reaction: {} @ {}:{}:{})",
                    first.fn_name, first.source_file, first.line, first.col
                )
            } else {
                "top-level async turn promise hung pending after quiescence".into()
            }
        } else {
            format!(
                "{} pending Promise(s) and {} pending host promise(s) remained rooted at turn end",
                h.pending_promises.pending_count, h.pending_host_promises
            )
        };
        let span = frames.first().and_then(SourceSpan::from_frame);
        findings.push(
            Finding::error("hygiene", "HYGIENE_HUNG_PROMISE", msg)
                .with_span(span)
                .with_stack(frames)
                .with_details(JsonValue::object([
                    (
                        "hungTopLevel",
                        JsonValue::Bool(h.hung_top_level_promise),
                    ),
                    (
                        "pendingCount",
                        JsonValue::Number(h.pending_promises.pending_count as f64),
                    ),
                    (
                        "pendingHostPromises",
                        JsonValue::Number(h.pending_host_promises as f64),
                    ),
                    ("reactionClosures", JsonValue::Array(reaction_labels)),
                ])),
        );
    }

    // 2. Unhandled Promise rejections.
    for rep in &h.unhandled_rejections {
        let span = rep.vm_frames.last().and_then(SourceSpan::from_frame);
        findings.push(
            Finding::error(
                "hygiene",
                "HYGIENE_UNHANDLED_REJECTION",
                format!("unhandled promise rejection: {}", rep.summary),
            )
            .with_span(span)
            .with_stack(rep.vm_frames.clone())
            .with_details(JsonValue::object([
                ("summary", JsonValue::String(rep.summary.clone())),
                (
                    "overflow",
                    JsonValue::Number(h.unhandled_rejections_overflow as f64),
                ),
            ])),
        );
    }
    if h.unhandled_rejections.is_empty() && h.unhandled_rejections_overflow > 0 {
        findings.push(
            Finding::error(
                "hygiene",
                "HYGIENE_UNHANDLED_REJECTION",
                format!(
                    "{} overflow unhandled promise rejection(s) occurred",
                    h.unhandled_rejections_overflow
                ),
            )
            .with_details(JsonValue::object([(
                "overflow",
                JsonValue::Number(h.unhandled_rejections_overflow as f64),
            )])),
        );
    }

    // 3. Leaked virtual timers / intervals.
    if !cfg.allow_timers && h.pending_timers > 0 {
        findings.push(
            Finding::error(
                "hygiene",
                "HYGIENE_LEAKED_TIMER",
                format!(
                    "{} orphan virtual timer(s) remained active at turn end",
                    h.pending_timers
                ),
            )
            .with_details(JsonValue::object([(
                "pendingTimers",
                JsonValue::Number(h.pending_timers as f64),
            )])),
        );
    }

    // 4. Leaked CapTable slots beyond baseline prelude.
    if h.cap_live_delta > 0 {
        findings.push(
            Finding::error(
                "hygiene",
                "HYGIENE_LEAKED_CAP",
                format!(
                    "{} live HostCap slot(s) leaked beyond turn baseline",
                    h.cap_live_delta
                ),
            )
            .with_details(JsonValue::object([(
                "capLiveDelta",
                JsonValue::Number(h.cap_live_delta as f64),
            )])),
        );
    }

    // 5. Leaked ibex-seam HandleTable entries.
    if leaked_handle_delta > 0 {
        findings.push(
            Finding::error(
                "hygiene",
                "HYGIENE_LEAKED_HANDLE",
                format!(
                    "{leaked_handle_delta} live HandleTable handle(s) leaked beyond turn baseline"
                ),
            )
            .with_details(JsonValue::object([(
                "leakedHandles",
                JsonValue::Number(leaked_handle_delta as f64),
            )])),
        );
    }

    // 6. Unexpected globalThis mutations.
    let allowed: HashSet<&str> = cfg.allowed_globals.iter().map(String::as_str).collect();
    let unexpected: Vec<String> = h
        .added_globals
        .iter()
        .filter(|k| !allowed.contains(k.as_str()))
        .cloned()
        .collect();
    if !unexpected.is_empty() {
        let mut f = match cfg.global_pollution_severity {
            Severity::Error => Finding::error(
                "hygiene",
                "HYGIENE_GLOBAL_POLLUTION",
                format!(
                    "unexpected globalThis property mutation(s): {}",
                    unexpected.join(", ")
                ),
            ),
            Severity::Warning => Finding::warning(
                "hygiene",
                "HYGIENE_GLOBAL_POLLUTION",
                format!(
                    "unexpected globalThis property mutation(s): {}",
                    unexpected.join(", ")
                ),
            ),
            Severity::Info => Finding::info(
                "hygiene",
                "HYGIENE_GLOBAL_POLLUTION",
                format!(
                    "unexpected globalThis property mutation(s): {}",
                    unexpected.join(", ")
                ),
            ),
        };
        f = f.with_details(JsonValue::object([(
            "addedGlobals",
            JsonValue::Array(unexpected.into_iter().map(JsonValue::String).collect()),
        )]));
        findings.push(f);
    }

    findings
}
