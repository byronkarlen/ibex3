//! Declarative temporal effect-stream predicates (`EffectRule`) and stateful
//! `ProtocolOracle` trait (`LLP 0018.002 §2.6`).
//!
//! @ref LLP 0018.002#26-temporal-protocol-oracles-cratesibex-verifysrcprotocolrs — EffectRule predicates & ProtocolOracle

use crate::report::{Finding, SourceSpan};
use crate::world::TurnRecord;
use crate::verify_rt::{JsonValue, ReplayEvent};
use std::collections::HashMap;

/// Declarative temporal predicate over a turn's ordered host capability calls.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EffectRule {
    /// Every invocation of `second` must be preceded by at least one successful invocation of `first`.
    Before { first: String, second: String },
    /// `tool` may be invoked at most `max` times during the turn.
    AtMost { tool: String, max: usize },
    /// `tool` must be invoked exactly `count` times during the turn.
    Exactly { tool: String, count: usize },
    /// Once `trigger_tool` has been invoked, `forbidden_tool` must never be invoked afterward.
    AbsentAfter {
        trigger_tool: String,
        forbidden_tool: String,
    },
}

/// Stateful domain oracle inspecting a completed [`TurnRecord`] for conservation or protocol
/// invariants (`LLP 0018.002 §2.6`).
pub trait ProtocolOracle {
    fn name(&self) -> &str;
    fn check_trace(&self, record: &TurnRecord) -> Vec<Finding>;
}

/// Evaluate a slice of [`EffectRule`] predicates against `record.report.tool_calls`.
pub fn check_effect_rules(record: &TurnRecord, rules: &[EffectRule]) -> Vec<Finding> {
    let mut findings = Vec::new();
    let calls = &record.report.tool_calls;

    for rule in rules {
        match rule {
            EffectRule::Before { first, second } => {
                // Evaluate chronologically over journal events when available so in-flight or
                // rejected async `first` calls NEVER satisfy `Before` for `second`!
                let has_journal_invokes = record
                    .journal
                    .events
                    .iter()
                    .any(|e| matches!(e, ReplayEvent::CapInvoke { .. }));
                if has_journal_invokes {
                    let mut seq_to_tool: HashMap<u64, &str> = HashMap::new();
                    let mut seen_first = false;
                    for ev in &record.journal.events {
                        match ev {
                            ReplayEvent::CapInvoke { seq, tool, .. } => {
                                seq_to_tool.insert(*seq, tool.as_str());
                                if tool == second && !seen_first {
                                    let call = calls.iter().find(|c| c.seq == *seq);
                                    let stack = call.map(|c| c.stack.clone()).unwrap_or_default();
                                    let span = stack.last().and_then(SourceSpan::from_frame);
                                    findings.push(
                                        Finding::error(
                                            "protocol",
                                            "PROTOCOL_ORDER_VIOLATION",
                                            format!(
                                                "tool '{second}' (seq #{seq}) invoked before prerequisite '{first}' completed successfully"
                                            ),
                                        )
                                        .with_span(span)
                                        .with_stack(stack)
                                        .with_details(JsonValue::object([
                                            ("rule", JsonValue::String("Before".into())),
                                            ("first", JsonValue::String(first.clone())),
                                            ("second", JsonValue::String(second.clone())),
                                            ("seq", JsonValue::Number(*seq as f64)),
                                        ])),
                                    );
                                    break;
                                }
                            }
                            ReplayEvent::SyncCapReturn { seq, ok: true, .. }
                            | ReplayEvent::PromiseSettle {
                                seq,
                                fulfilled: true,
                                ..
                            } if seq_to_tool.get(seq).copied() == Some(first.as_str()) => {
                                seen_first = true;
                            }
                            _ => {}
                        }
                    }
                } else {
                    let mut seen_first = false;
                    for call in calls {
                        if call.tool == *first && call.ok {
                            seen_first = true;
                        } else if call.tool == *second && !seen_first {
                            let span = call.stack.last().and_then(SourceSpan::from_frame);
                            findings.push(
                                Finding::error(
                                    "protocol",
                                    "PROTOCOL_ORDER_VIOLATION",
                                    format!(
                                        "tool '{second}' (seq #{}) invoked before prerequisite '{first}'",
                                        call.seq
                                    ),
                                )
                                .with_span(span)
                                .with_stack(call.stack.clone())
                                .with_details(JsonValue::object([
                                    ("rule", JsonValue::String("Before".into())),
                                    ("first", JsonValue::String(first.clone())),
                                    ("second", JsonValue::String(second.clone())),
                                    ("seq", JsonValue::Number(call.seq as f64)),
                                ])),
                            );
                            break;
                        }
                    }
                }
            }
            EffectRule::AtMost { tool, max } => {
                let matching: Vec<_> = calls.iter().filter(|c| c.tool == *tool).collect();
                if matching.len() > *max {
                    let offending = matching[*max];
                    let span = offending.stack.last().and_then(SourceSpan::from_frame);
                    findings.push(
                        Finding::error(
                            "protocol",
                            "PROTOCOL_CARDINALITY_VIOLATION",
                            format!(
                                "tool '{tool}' invoked {} times (allowed at most {max})",
                                matching.len()
                            ),
                        )
                        .with_span(span)
                        .with_stack(offending.stack.clone())
                        .with_details(JsonValue::object([
                            ("rule", JsonValue::String("AtMost".into())),
                            ("tool", JsonValue::String(tool.clone())),
                            ("actual", JsonValue::Number(matching.len() as f64)),
                            ("max", JsonValue::Number(*max as f64)),
                        ])),
                    );
                }
            }
            EffectRule::Exactly { tool, count } => {
                let matching: Vec<_> = calls.iter().filter(|c| c.tool == *tool).collect();
                if matching.len() != *count {
                    let stack = matching
                        .last()
                        .map(|c| c.stack.clone())
                        .unwrap_or_default();
                    let span = stack.last().and_then(SourceSpan::from_frame);
                    findings.push(
                        Finding::error(
                            "protocol",
                            "PROTOCOL_CARDINALITY_VIOLATION",
                            format!(
                                "tool '{tool}' invoked {} times (expected exactly {count})",
                                matching.len()
                            ),
                        )
                        .with_span(span)
                        .with_stack(stack)
                        .with_details(JsonValue::object([
                            ("rule", JsonValue::String("Exactly".into())),
                            ("tool", JsonValue::String(tool.clone())),
                            ("actual", JsonValue::Number(matching.len() as f64)),
                            ("expected", JsonValue::Number(*count as f64)),
                        ])),
                    );
                }
            }
            EffectRule::AbsentAfter {
                trigger_tool,
                forbidden_tool,
            } => {
                let mut triggered_seq: Option<u64> = None;
                for call in calls {
                    if let Some(t_seq) = triggered_seq {
                        if call.tool == *forbidden_tool {
                            let span = call.stack.last().and_then(SourceSpan::from_frame);
                            findings.push(
                                Finding::error(
                                    "protocol",
                                    "PROTOCOL_FORBIDDEN_AFTER",
                                    format!(
                                        "tool '{forbidden_tool}' (seq #{}) invoked after '{trigger_tool}' (seq #{t_seq})",
                                        call.seq
                                    ),
                                )
                                .with_span(span)
                                .with_stack(call.stack.clone())
                                .with_details(JsonValue::object([
                                    ("rule", JsonValue::String("AbsentAfter".into())),
                                    ("trigger", JsonValue::String(trigger_tool.clone())),
                                    ("forbidden", JsonValue::String(forbidden_tool.clone())),
                                    ("triggerSeq", JsonValue::Number(t_seq as f64)),
                                    ("seq", JsonValue::Number(call.seq as f64)),
                                ])),
                            );
                            break;
                        }
                    } else if call.tool == *trigger_tool {
                        triggered_seq = Some(call.seq);
                    }
                }
            }
        }
    }

    findings
}
