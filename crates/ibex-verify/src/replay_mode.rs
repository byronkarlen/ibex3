//! Sound `StrictSeq` and `PureReplay` tool-registry & timeline builders for `TestWorld`
//! (`LLP 0018.000 §2.3`).
//!
//! @ref LLP 0018.000#23-three-part-witness--single-result-type — StrictSeq & PureReplay registries

use crate::cap_boundary::CapabilityExport;
use crate::scenario::HostJournal;
use crate::verify_rt::{
    EffectClass, JsonValue, PendingAsyncSpec, ReplayClockQueue, ReplayEvent, ReplayTimelineEvent,
    ReplayToolSpec, ReplayValue, ToolError, ToolHandler, ToolMeta, ToolOutcome, ToolRegistry,
    decode_replay_tool_error,
};
use std::collections::{HashMap, HashSet, VecDeque};
use std::sync::{Arc, Mutex};

pub(crate) type ExpectedInvokesQueue = Arc<Mutex<VecDeque<(u64, String, ReplayValue)>>>;
pub(crate) type PendingSyncReturns = Arc<Mutex<HashMap<u64, (bool, ReplayValue)>>>;

pub(crate) struct StrictReplaySetup {
    pub registry: ToolRegistry,
    pub cap_exports: Vec<CapabilityExport>,
    pub clock_queue: Arc<Mutex<ReplayClockQueue>>,
    pub timeline: VecDeque<ReplayTimelineEvent>,
    pub rng_queue: Arc<Mutex<VecDeque<u64>>>,
    pub rng_underflow: Arc<Mutex<bool>>,
    pub expected_invokes: ExpectedInvokesQueue,
    pub sync_returns: PendingSyncReturns,
    pub divergence: Arc<Mutex<Option<String>>>,
    pub stop_fuel_cap: Option<u64>,
}

fn split_exact_cap_name(name: &str) -> Option<(String, String)> {
    if !name.starts_with("exact:") {
        return None;
    }
    let dot = name.rfind('.')?;
    let cap_spec = &name[..dot];
    let export_name = &name[dot + 1..];
    if cap_spec.len() > "exact:".len() && !export_name.is_empty() {
        Some((cap_spec.to_owned(), export_name.to_owned()))
    } else {
        None
    }
}

fn register_replay_target(
    registry: &mut ToolRegistry,
    cap_exports: &mut Vec<CapabilityExport>,
    host_cap_map: &HashMap<String, (String, String)>,
    meta: ToolMeta,
    handler: ToolHandler,
) -> Result<(), String> {
    if let Some((cap_spec, export_name)) = host_cap_map
        .get(&meta.name)
        .cloned()
        .or_else(|| split_exact_cap_name(&meta.name))
    {
        cap_exports.push(CapabilityExport {
            cap_spec,
            export_name,
            meta,
            handler,
        });
    } else {
        registry.register(meta, handler)?;
    }
    Ok(())
}

pub(crate) fn build_strict_seq_replay(
    journal: &HostJournal,
    tool_specs: &[ReplayToolSpec],
    host_caps: &[CapabilityExport],
) -> Result<StrictReplaySetup, String> {
    let mut clock_reads = VecDeque::new();
    let mut rng_draws = VecDeque::new();
    let mut timeline = VecDeque::new();
    let mut tool_names: Vec<String> = Vec::new();
    let mut expected_invokes = VecDeque::new();
    let mut sync_returns: HashMap<u64, (bool, ReplayValue)> = HashMap::new();
    let mut async_seqs: HashSet<u64> = HashSet::new();
    let mut stop_fuel_cap: Option<u64> = None;

    for spec in tool_specs {
        if !tool_names.contains(&spec.name) {
            tool_names.push(spec.name.clone());
        }
    }
    for ev in &journal.events {
        match ev {
            ReplayEvent::ClockRead { now_ms } => clock_reads.push_back(*now_ms),
            ReplayEvent::RngDraw { word } => rng_draws.push_back(*word),
            ReplayEvent::TimerFire {
                timer_id,
                fired_at_ms,
            } => timeline.push_back(ReplayTimelineEvent::TimerFire {
                timer_id: *timer_id,
                fired_at_ms: *fired_at_ms,
            }),
            ReplayEvent::CapInvoke { seq, tool, args } => {
                if !tool_names.contains(tool) {
                    tool_names.push(tool.clone());
                }
                expected_invokes.push_back((*seq, tool.clone(), args.clone()));
            }
            ReplayEvent::SyncCapReturn { seq, ok, value } => {
                if sync_returns.insert(*seq, (*ok, value.clone())).is_some() {
                    return Err(format!(
                        "malformed HostJournal: duplicate SyncCapReturn for seq #{seq}"
                    ));
                }
            }
            ReplayEvent::PromiseSettle {
                seq,
                settled_at_ms,
                fulfilled,
                value,
            } => {
                async_seqs.insert(*seq);
                timeline.push_back(ReplayTimelineEvent::PromiseSettle {
                    seq: *seq,
                    settled_at_ms: *settled_at_ms,
                    fulfilled: *fulfilled,
                    value: value.clone(),
                });
            }
            ReplayEvent::StopAtFuel { fuel_spent, reason } => {
                if reason != "out_of_memory" {
                    stop_fuel_cap = Some(match stop_fuel_cap {
                        Some(c) => c.min(*fuel_spent),
                        None => *fuel_spent,
                    });
                }
            }
        }
    }

    let policy_map: HashMap<String, ReplayToolSpec> = tool_specs
        .iter()
        .cloned()
        .map(|s| (s.name.clone(), s))
        .collect();
    let expected_arc = Arc::new(Mutex::new(expected_invokes));
    let sync_arc = Arc::new(Mutex::new(sync_returns));
    let async_arc = Arc::new(async_seqs);
    let divergence: Arc<Mutex<Option<String>>> = Arc::new(Mutex::new(None));

    let host_cap_map: HashMap<String, (String, String)> = host_caps
        .iter()
        .map(|c| (c.meta.name.clone(), (c.cap_spec.clone(), c.export_name.clone())))
        .collect();
    let mut registry = ToolRegistry::new();
    let mut cap_exports = Vec::new();
    for name in tool_names {
        let exp_c = Arc::clone(&expected_arc);
        let ret_c = Arc::clone(&sync_arc);
        let async_c = Arc::clone(&async_arc);
        let div_c = Arc::clone(&divergence);
        let tname = name.clone();
        let spec = policy_map.get(&name);
        let meta_is_async = spec.map(|s| s.is_async).unwrap_or(false);
        let input_schema = if spec.map(|s| s.expects_object_arg).unwrap_or(false) {
            JsonValue::object([("type", JsonValue::String("object".into()))])
        } else {
            JsonValue::Object(Default::default())
        };
        let meta = ToolMeta {
            name: name.clone(),
            description: "strict replay tool".into(),
            input_schema,
            output_schema: None,
            effect: spec.map(|s| s.effect).unwrap_or(EffectClass::Read),
            taints: spec.map(|s| s.taints).unwrap_or(0),
            forbids_taint: spec.map(|s| s.forbids_taint).unwrap_or(0),
            allows_declassify: false,
            max_calls_per_task: None,
            is_async: meta_is_async,
        };
        let handler: ToolHandler = Arc::new(move |vm, args| {
            let next = exp_c.lock().unwrap().pop_front();
            let Some((seq, exp_tool, exp_args)) = next else {
                let msg = format!("replay diverged: unexpected extra call to '{tname}'");
                *div_c.lock().unwrap() = Some(msg.clone());
                return Err(ToolError::Failed(msg));
            };
            let actual_args = ReplayValue::from_json(&args);
            if exp_tool != tname || exp_args != actual_args {
                let msg = format!(
                    "replay diverged at seq #{seq}: expected {exp_tool}({exp_args:?}), got {tname}({actual_args:?})"
                );
                *div_c.lock().unwrap() = Some(msg.clone());
                return Err(ToolError::Failed(msg));
            }
            if async_c.contains(&seq)
                || (meta_is_async && !ret_c.lock().unwrap().contains_key(&seq))
            {
                return Ok(ToolOutcome::PendingAsync(PendingAsyncSpec::External {
                    external_id: None,
                    on_registered: None,
                }));
            }
            let Some((ok, rv)) = ret_c.lock().unwrap().remove(&seq) else {
                let msg = format!("replay diverged: missing response for seq #{seq}");
                *div_c.lock().unwrap() = Some(msg.clone());
                return Err(ToolError::Failed(msg));
            };
            if !ok {
                return Err(decode_replay_tool_error(rv));
            }
            let js_v = rv.to_js(vm).map_err(ToolError::Failed)?;
            Ok(ToolOutcome::RawJs(js_v))
        });
        register_replay_target(
            &mut registry,
            &mut cap_exports,
            &host_cap_map,
            meta,
            handler,
        )?;
    }

    Ok(StrictReplaySetup {
        registry,
        cap_exports,
        clock_queue: Arc::new(Mutex::new(ReplayClockQueue {
            reads: clock_reads,
            underflow: false,
        })),
        timeline,
        rng_queue: Arc::new(Mutex::new(rng_draws)),
        rng_underflow: Arc::new(Mutex::new(false)),
        expected_invokes: expected_arc,
        sync_returns: sync_arc,
        divergence,
        stop_fuel_cap,
    })
}

pub(crate) fn build_pure_replay_registry(
    journal: &HostJournal,
    tool_specs: &[ReplayToolSpec],
    host_caps: &[CapabilityExport],
) -> Result<(ToolRegistry, Vec<CapabilityExport>), String> {
    let policy_map: HashMap<String, ReplayToolSpec> = tool_specs
        .iter()
        .cloned()
        .map(|s| (s.name.clone(), s))
        .collect();
    for spec in tool_specs {
        if spec.effect != EffectClass::Pure {
            return Err(format!(
                "PureReplay refused: tool '{}' has effect '{}' (only 'pure' tools allowed)",
                spec.name,
                spec.effect.as_str()
            ));
        }
    }
    let mut invocations: HashMap<u64, (String, String)> = HashMap::new();
    let mut memo: HashMap<(String, String), (bool, ReplayValue, bool)> = HashMap::new();
    let mut tool_names: Vec<String> = tool_specs.iter().map(|s| s.name.clone()).collect();

    for ev in &journal.events {
        match ev {
            ReplayEvent::CapInvoke { seq, tool, args } => {
                if let Some(spec) = policy_map.get(tool)
                    && spec.effect != EffectClass::Pure
                {
                    return Err(format!(
                        "PureReplay refused: journal tool '{tool}' is not Pure"
                    ));
                }
                if !policy_map.contains_key(tool) {
                    return Err(format!(
                        "PureReplay refused: journal tool '{tool}' has undeclared EffectClass"
                    ));
                }
                if !tool_names.contains(tool) {
                    tool_names.push(tool.clone());
                }
                invocations.insert(*seq, (tool.clone(), args.to_json_tagged().to_json_string()));
            }
            ReplayEvent::SyncCapReturn { seq, ok, value } => {
                if let Some((t, a)) = invocations.get(seq) {
                    memo.insert((t.clone(), a.clone()), (*ok, value.clone(), false));
                }
            }
            ReplayEvent::PromiseSettle {
                seq,
                fulfilled,
                value,
                ..
            } => {
                if let Some((t, a)) = invocations.get(seq) {
                    memo.insert((t.clone(), a.clone()), (*fulfilled, value.clone(), true));
                }
            }
            _ => {}
        }
    }

    let host_cap_map: HashMap<String, (String, String)> = host_caps
        .iter()
        .map(|c| (c.meta.name.clone(), (c.cap_spec.clone(), c.export_name.clone())))
        .collect();
    let memo_arc = Arc::new(memo);
    let mut registry = ToolRegistry::new();
    let mut cap_exports = Vec::new();
    for name in tool_names {
        let m_c = Arc::clone(&memo_arc);
        let tname = name.clone();
        let spec = policy_map.get(&name);
        let is_async = spec.map(|s| s.is_async).unwrap_or(false);
        let input_schema = if spec.map(|s| s.expects_object_arg).unwrap_or(false) {
            JsonValue::object([("type", JsonValue::String("object".into()))])
        } else {
            JsonValue::Object(Default::default())
        };
        let meta = ToolMeta {
            name: name.clone(),
            description: "pure memoized replay tool".into(),
            input_schema,
            output_schema: None,
            effect: EffectClass::Pure,
            taints: spec.map(|s| s.taints).unwrap_or(0),
            forbids_taint: spec.map(|s| s.forbids_taint).unwrap_or(0),
            allows_declassify: false,
            max_calls_per_task: None,
            is_async,
        };
        let handler: ToolHandler = Arc::new(move |vm, args| {
            let key = (
                tname.clone(),
                ReplayValue::from_json(&args)
                    .to_json_tagged()
                    .to_json_string(),
            );
            let Some((ok, rv, was_async)) = m_c.get(&key) else {
                return Err(ToolError::Failed(format!(
                    "PureReplay cache miss for {tname}({args:?})"
                )));
            };
            if *was_async || is_async {
                let outcome = if *ok {
                    Ok(rv.clone())
                } else {
                    Err(match rv {
                        ReplayValue::String(s) => s.clone(),
                        other => format!("{other:?}"),
                    })
                };
                return Ok(ToolOutcome::PendingAsync(PendingAsyncSpec::Local {
                    delay_ms: 0,
                    outcome,
                }));
            }
            if !ok {
                return Err(decode_replay_tool_error(rv.clone()));
            }
            let js_v = rv.to_js(vm).map_err(ToolError::Failed)?;
            Ok(ToolOutcome::RawJs(js_v))
        });
        register_replay_target(
            &mut registry,
            &mut cap_exports,
            &host_cap_map,
            meta,
            handler,
        )?;
    }
    Ok((registry, cap_exports))
}
