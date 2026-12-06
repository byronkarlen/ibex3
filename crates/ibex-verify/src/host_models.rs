//! Resettable, cloneable deterministic host backends (`HostModel`, `StatelessHostModel`, and
//! commit-tracked `KvHostModel`) for `TestWorld` (`LLP 0018.000 §2.2`, `LLP 0018.002 §2.4`).
//!
//! @ref LLP 0018.000#22-testworld-hostmodel--hostboundary-cratesibex-verify — HostModel & StatelessHostModel
//! @ref LLP 0018.002#24-unified-hostmodel-crash-at-commit--upgrade-runner-cratesibex-verifysrccrash_restartrs — CommitTrackedHostModel synchronous InterruptHandle::request_abort()

use crate::cap_boundary::CapabilityExport;
use crate::world::replay_value_to_json;
use crate::verify_rt::{
    EffectClass, JsonValue, PendingAsyncSpec, ReplayValue, ToolError, ToolHandler, ToolMeta,
    ToolOutcome, ToolRegistry,
};
use ibex_vm::InterruptHandle;
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

/// Resettable, cloneable deterministic host backend for verification trials.
pub trait HostModel: Send + Sync {
    /// Create an independent deep clone with identical durable state for a fresh trial.
    fn clone_box(&self) -> Box<dyn HostModel>;
    /// Register `tools.*` capabilities backed by this host model.
    fn register_tools(&self, registry: &mut ToolRegistry) -> Result<(), String>;
    /// Canonical snapshot of durable host-side state (`ReplayValue::Null` if stateless).
    fn state_snapshot(&self) -> ReplayValue;
    /// Optional durable state restore (used by crash-restart / upgrade rehearsals).
    fn load_state_snapshot(&self, _state: &ReplayValue) -> Result<(), String> {
        Ok(())
    }
    /// Number of durable mutating commits executed so far on this model instance.
    fn commit_count(&self) -> u32 {
        0
    }
    /// Arm a deterministic crash immediately after durable commit `c` (1-based).
    /// Implementations MUST capture `D_c`, latch `crashed = true`, and synchronously trigger
    /// `interrupt.request_abort()` before returning `Ok(...)` (`LLP 0018.002 §2.4`).
    fn arm_crash_after_commit(&self, _commit: Option<u32>, _interrupt: Option<InterruptHandle>) {}
    /// Returns `true` if a crash-after-commit cut has triggered on this model instance.
    fn crashed(&self) -> bool {
        false
    }
    /// Exact durable snapshot `D_c` captured atomically at the armed crash commit point.
    fn crashed_snapshot(&self) -> Option<ReplayValue> {
        None
    }
    /// Optional `exact:*` virtual capability exports bridged via
    /// [`crate::VerifyCapabilityResolver`].
    fn capability_exports(&self) -> Vec<CapabilityExport> {
        Vec::new()
    }
}

/// Stateless no-op [`HostModel`] for pure modules and snippet tests without external tools.
#[derive(Clone, Default)]
pub struct StatelessHostModel;

impl HostModel for StatelessHostModel {
    fn clone_box(&self) -> Box<dyn HostModel> {
        Box::new(Self)
    }

    fn register_tools(&self, _registry: &mut ToolRegistry) -> Result<(), String> {
        Ok(())
    }

    fn state_snapshot(&self) -> ReplayValue {
        ReplayValue::Null
    }
}

#[derive(Clone, Default)]
struct KvInner {
    map: BTreeMap<String, JsonValue>,
    commits: u32,
    crash_after_commit: Option<u32>,
    crashed: bool,
    crashed_snapshot: Option<ReplayValue>,
    interrupt: Option<InterruptHandle>,
}

/// Built-in deterministic, commit-tracked key-value [`HostModel`] exposing `kv_get`, `kv_put`,
/// `kv_delete`, and `kv_list` (sync or async) plus optional `exact:kv` capability exports.
///
/// Implements exact crash-at-commit semantics via synchronous [`InterruptHandle::request_abort`],
/// polled immediately on native callback return (`crates/ibex-vm/src/host.rs:1227-1230`) so zero
/// guest `catch`/`finally` instructions execute after commit `c`.
#[derive(Clone)]
pub struct KvHostModel {
    inner: Arc<Mutex<KvInner>>,
    async_delay_ms: Option<i64>,
    expose_exact_cap: bool,
}

impl Default for KvHostModel {
    fn default() -> Self {
        Self::new()
    }
}

impl KvHostModel {
    pub fn new() -> Self {
        Self {
            inner: Arc::new(Mutex::new(KvInner::default())),
            async_delay_ms: None,
            expose_exact_cap: false,
        }
    }

    pub fn with_entries(entries: impl IntoIterator<Item = (String, JsonValue)>) -> Self {
        let mut map = BTreeMap::new();
        for (k, v) in entries {
            map.insert(k, v);
        }
        Self {
            inner: Arc::new(Mutex::new(KvInner {
                map,
                ..KvInner::default()
            })),
            async_delay_ms: None,
            expose_exact_cap: false,
        }
    }

    pub fn with_async_delay_ms(mut self, delay_ms: i64) -> Self {
        self.async_delay_ms = Some(delay_ms.max(0));
        self
    }

    pub fn with_exact_cap(mut self, enabled: bool) -> Self {
        self.expose_exact_cap = enabled;
        self
    }

    pub fn entries(&self) -> BTreeMap<String, JsonValue> {
        self.inner.lock().unwrap().map.clone()
    }

    fn map_to_replay_value(map: &BTreeMap<String, JsonValue>) -> ReplayValue {
        ReplayValue::Object(
            map.iter()
                .map(|(k, v)| (k.clone(), ReplayValue::from_json(v)))
                .collect(),
        )
    }

    fn build_tool_specs(&self) -> Vec<(ToolMeta, ToolHandler)> {
        let delay = self.async_delay_ms;
        let is_async = delay.is_some();

        let make_out = move |j: JsonValue| -> Result<ToolOutcome, ToolError> {
            if let Some(d) = delay {
                Ok(ToolOutcome::PendingAsync(PendingAsyncSpec::Local {
                    delay_ms: d,
                    outcome: Ok(ReplayValue::from_json(&j)),
                }))
            } else {
                Ok(ToolOutcome::Sync(j))
            }
        };

        let get_state = Arc::clone(&self.inner);
        let get_meta = ToolMeta {
            name: "kv_get".into(),
            description: "Read a key from the durable KV store".into(),
            input_schema: JsonValue::object([
                ("type", JsonValue::String("object".into())),
                (
                    "required",
                    JsonValue::Array(vec![JsonValue::String("key".into())]),
                ),
            ]),
            output_schema: None,
            effect: EffectClass::Read,
            taints: 0,
            forbids_taint: 0,
            allows_declassify: false,
            max_calls_per_task: None,
            is_async,
        };
        let get_handler: ToolHandler = Arc::new(move |_vm, args| {
            let key = args
                .get("key")
                .and_then(JsonValue::as_str)
                .ok_or_else(|| ToolError::InvalidArgs("missing string field 'key'".into()))?;
            let g = get_state.lock().unwrap();
            if g.crashed {
                return Err(ToolError::Failed("host crashed".into()));
            }
            let val = g.map.get(key).cloned().unwrap_or(JsonValue::Null);
            make_out(val)
        });

        let put_state = Arc::clone(&self.inner);
        let put_meta = ToolMeta {
            name: "kv_put".into(),
            description: "Write a key/value pair into the durable KV store".into(),
            input_schema: JsonValue::object([
                ("type", JsonValue::String("object".into())),
                (
                    "required",
                    JsonValue::Array(vec![
                        JsonValue::String("key".into()),
                        JsonValue::String("value".into()),
                    ]),
                ),
            ]),
            output_schema: None,
            effect: EffectClass::Effect,
            taints: 0,
            forbids_taint: 0,
            allows_declassify: false,
            max_calls_per_task: None,
            is_async,
        };
        let put_handler: ToolHandler = Arc::new(move |_vm, args| {
            let key = args
                .get("key")
                .and_then(JsonValue::as_str)
                .ok_or_else(|| ToolError::InvalidArgs("missing string field 'key'".into()))?
                .to_owned();
            let val = args.get("value").cloned().unwrap_or(JsonValue::Null);
            let mut g = put_state.lock().unwrap();
            if g.crashed {
                return Err(ToolError::Failed("host crashed".into()));
            }
            g.map.insert(key, val);
            g.commits = g.commits.saturating_add(1);
            if g.crash_after_commit == Some(g.commits) {
                g.crashed_snapshot = Some(Self::map_to_replay_value(&g.map));
                g.crashed = true;
                if let Some(ref handle) = g.interrupt {
                    handle.request_abort();
                }
                return Ok(ToolOutcome::Sync(JsonValue::Bool(true)));
            }
            drop(g);
            make_out(JsonValue::Bool(true))
        });

        let del_state = Arc::clone(&self.inner);
        let del_meta = ToolMeta {
            name: "kv_delete".into(),
            description: "Delete a key from the durable KV store".into(),
            input_schema: JsonValue::object([
                ("type", JsonValue::String("object".into())),
                (
                    "required",
                    JsonValue::Array(vec![JsonValue::String("key".into())]),
                ),
            ]),
            output_schema: None,
            effect: EffectClass::Effect,
            taints: 0,
            forbids_taint: 0,
            allows_declassify: false,
            max_calls_per_task: None,
            is_async,
        };
        let del_handler: ToolHandler = Arc::new(move |_vm, args| {
            let key = args
                .get("key")
                .and_then(JsonValue::as_str)
                .ok_or_else(|| ToolError::InvalidArgs("missing string field 'key'".into()))?;
            let mut g = del_state.lock().unwrap();
            if g.crashed {
                return Err(ToolError::Failed("host crashed".into()));
            }
            let existed = g.map.remove(key).is_some();
            g.commits = g.commits.saturating_add(1);
            if g.crash_after_commit == Some(g.commits) {
                g.crashed_snapshot = Some(Self::map_to_replay_value(&g.map));
                g.crashed = true;
                if let Some(ref handle) = g.interrupt {
                    handle.request_abort();
                }
                return Ok(ToolOutcome::Sync(JsonValue::Bool(existed)));
            }
            drop(g);
            make_out(JsonValue::Bool(existed))
        });

        let list_state = Arc::clone(&self.inner);
        let list_meta = ToolMeta {
            name: "kv_list".into(),
            description: "List all keys in the durable KV store".into(),
            input_schema: JsonValue::object([("type", JsonValue::String("object".into()))]),
            output_schema: None,
            effect: EffectClass::Read,
            taints: 0,
            forbids_taint: 0,
            allows_declassify: false,
            max_calls_per_task: None,
            is_async,
        };
        let list_handler: ToolHandler = Arc::new(move |_vm, args| {
            let prefix = args.get("prefix").and_then(JsonValue::as_str).unwrap_or("");
            let g = list_state.lock().unwrap();
            if g.crashed {
                return Err(ToolError::Failed("host crashed".into()));
            }
            let keys: Vec<JsonValue> = g
                .map
                .keys()
                .filter(|k| k.starts_with(prefix))
                .cloned()
                .map(JsonValue::String)
                .collect();
            make_out(JsonValue::Array(keys))
        });

        vec![
            (get_meta, get_handler),
            (put_meta, put_handler),
            (del_meta, del_handler),
            (list_meta, list_handler),
        ]
    }
}

impl HostModel for KvHostModel {
    fn clone_box(&self) -> Box<dyn HostModel> {
        let g = self.inner.lock().unwrap();
        Box::new(Self {
            inner: Arc::new(Mutex::new(KvInner {
                map: g.map.clone(),
                commits: 0,
                crash_after_commit: None,
                crashed: false,
                crashed_snapshot: None,
                interrupt: None,
            })),
            async_delay_ms: self.async_delay_ms,
            expose_exact_cap: self.expose_exact_cap,
        })
    }

    fn register_tools(&self, registry: &mut ToolRegistry) -> Result<(), String> {
        for (meta, handler) in self.build_tool_specs() {
            registry.register(meta, handler)?;
        }
        Ok(())
    }

    fn state_snapshot(&self) -> ReplayValue {
        let g = self.inner.lock().unwrap();
        Self::map_to_replay_value(&g.map)
    }

    fn load_state_snapshot(&self, state: &ReplayValue) -> Result<(), String> {
        let mut g = self.inner.lock().unwrap();
        g.map.clear();
        g.commits = 0;
        g.crashed = false;
        g.crashed_snapshot = None;
        g.crash_after_commit = None;
        g.interrupt = None;
        match state {
            ReplayValue::Null | ReplayValue::Undefined => Ok(()),
            ReplayValue::Object(entries) => {
                for (k, v) in entries {
                    let jv = replay_value_to_json(v)?;
                    g.map.insert(k.clone(), jv);
                }
                Ok(())
            }
            other => Err(format!("KvHostModel expected Object state, got {other:?}")),
        }
    }

    fn commit_count(&self) -> u32 {
        self.inner.lock().unwrap().commits
    }

    fn arm_crash_after_commit(&self, commit: Option<u32>, interrupt: Option<InterruptHandle>) {
        let mut g = self.inner.lock().unwrap();
        g.crash_after_commit = commit;
        g.interrupt = interrupt;
        g.crashed = false;
        g.crashed_snapshot = None;
    }

    fn crashed(&self) -> bool {
        self.inner.lock().unwrap().crashed
    }

    fn crashed_snapshot(&self) -> Option<ReplayValue> {
        self.inner.lock().unwrap().crashed_snapshot.clone()
    }

    fn capability_exports(&self) -> Vec<CapabilityExport> {
        if !self.expose_exact_cap {
            return Vec::new();
        }
        self.build_tool_specs()
            .into_iter()
            .map(|(mut meta, handler)| {
                let export_name = meta
                    .name
                    .strip_prefix("kv_")
                    .unwrap_or(&meta.name)
                    .to_owned();
                meta.name = format!("exact_kv_{export_name}");
                CapabilityExport {
                    cap_spec: "exact:kv".into(),
                    export_name,
                    meta,
                    handler,
                }
            })
            .collect()
    }
}
