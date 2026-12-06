//! Three-part portable verification witness (`Scenario`, `HostJournal`, optional `Expect`)
//! supporting both compiled ES module exports and Code-Mode snippets (`LLP 0018.000 §2.3`).
//!
//! @ref LLP 0018.000#23-three-part-witness--single-result-type — Scenario, HostJournal, Expect & WitnessArtifact

use crate::verify_rt::{
    JsonValue, REPLAY_FORMAT_VERSION, ReplayEvent, ReplayFidelity, ReplayToolSpec, ReplayValue,
    sha256_hex,
};
use std::collections::BTreeMap;

/// Target executable code unit for `TestWorld` — either a real ES/TS module export or a
/// Code-Mode agent snippet wrapped as `export default (async () => { ... })()`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CodeSpec {
    Module {
        source: String,
        filename: String,
        is_typescript: bool,
        export_name: String,
        args: Vec<ReplayValue>,
    },
    AgentSnippet {
        source: String,
        filename: String,
        is_typescript: bool,
    },
}

impl CodeSpec {
    pub fn module(
        source: impl Into<String>,
        filename: impl Into<String>,
        export_name: impl Into<String>,
        args: Vec<ReplayValue>,
    ) -> Self {
        let filename = filename.into();
        let is_typescript = filename.ends_with(".ts") || filename.ends_with(".tsx");
        Self::Module {
            source: source.into(),
            filename,
            is_typescript,
            export_name: export_name.into(),
            args,
        }
    }

    pub fn snippet(source: impl Into<String>, filename: impl Into<String>) -> Self {
        let filename = filename.into();
        let is_typescript = filename.ends_with(".ts") || filename.ends_with(".tsx");
        Self::AgentSnippet {
            source: source.into(),
            filename,
            is_typescript,
        }
    }

    pub fn source(&self) -> &str {
        match self {
            Self::Module { source, .. } | Self::AgentSnippet { source, .. } => source,
        }
    }

    pub fn filename(&self) -> &str {
        match self {
            Self::Module { filename, .. } | Self::AgentSnippet { filename, .. } => filename,
        }
    }

    pub fn is_typescript(&self) -> bool {
        match self {
            Self::Module { is_typescript, .. } | Self::AgentSnippet { is_typescript, .. } => {
                *is_typescript
            }
        }
    }

    pub fn with_args(&self, args: Vec<ReplayValue>) -> Self {
        match self {
            Self::Module {
                source,
                filename,
                is_typescript,
                export_name,
                ..
            } => Self::Module {
                source: source.clone(),
                filename: filename.clone(),
                is_typescript: *is_typescript,
                export_name: export_name.clone(),
                args,
            },
            Self::AgentSnippet { .. } => self.clone(),
        }
    }

    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::Module {
                source,
                filename,
                is_typescript,
                export_name,
                args,
            } => JsonValue::object([
                ("kind", JsonValue::String("module".into())),
                ("source", JsonValue::String(source.clone())),
                ("filename", JsonValue::String(filename.clone())),
                ("isTypescript", JsonValue::Bool(*is_typescript)),
                ("exportName", JsonValue::String(export_name.clone())),
                (
                    "args",
                    JsonValue::Array(args.iter().map(ReplayValue::to_json_tagged).collect()),
                ),
            ]),
            Self::AgentSnippet {
                source,
                filename,
                is_typescript,
            } => JsonValue::object([
                ("kind", JsonValue::String("snippet".into())),
                ("source", JsonValue::String(source.clone())),
                ("filename", JsonValue::String(filename.clone())),
                ("isTypescript", JsonValue::Bool(*is_typescript)),
            ]),
        }
    }

    pub fn from_json(j: &JsonValue) -> Result<Self, String> {
        let kind = j
            .get("kind")
            .and_then(JsonValue::as_str)
            .ok_or("missing CodeSpec kind")?;
        let source = j
            .get("source")
            .and_then(JsonValue::as_str)
            .ok_or("missing CodeSpec source")?
            .to_owned();
        let filename = j
            .get("filename")
            .and_then(JsonValue::as_str)
            .unwrap_or("module.ts")
            .to_owned();
        let is_typescript = j
            .get("isTypescript")
            .and_then(JsonValue::as_bool)
            .unwrap_or(true);
        match kind {
            "module" => {
                let export_name = j
                    .get("exportName")
                    .and_then(JsonValue::as_str)
                    .unwrap_or("default")
                    .to_owned();
                let mut args = Vec::new();
                if let Some(arr) = j.get("args").and_then(JsonValue::as_array) {
                    for item in arr {
                        args.push(ReplayValue::from_json_tagged(item)?);
                    }
                }
                Ok(Self::Module {
                    source,
                    filename,
                    is_typescript,
                    export_name,
                    args,
                })
            }
            "snippet" => Ok(Self::AgentSnippet {
                source,
                filename,
                is_typescript,
            }),
            other => Err(format!("unknown CodeSpec kind '{other}'")),
        }
    }
}

/// Deterministic host environment parameters for a single verification scenario.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostConfig {
    pub initial_now_ms: i64,
    pub tz_offset_minutes: i32,
    pub rng_seed: u64,
    pub fuel_budget: u64,
    pub max_heap_bytes: usize,
    pub max_virtual_advance_ms: i64,
}

impl Default for HostConfig {
    fn default() -> Self {
        Self {
            initial_now_ms: 1_700_000_000_000,
            tz_offset_minutes: 0,
            rng_seed: 0x9e37_79b9_7f4a_7c15,
            fuel_budget: 2_000_000,
            max_heap_bytes: 32 * 1024 * 1024,
            max_virtual_advance_ms: 3_600_000,
        }
    }
}

impl HostConfig {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object([
            ("initialNowMs", JsonValue::Number(self.initial_now_ms as f64)),
            (
                "tzOffsetMinutes",
                JsonValue::Number(self.tz_offset_minutes as f64),
            ),
            ("rngSeed", JsonValue::String(self.rng_seed.to_string())),
            (
                "fuelBudget",
                JsonValue::String(self.fuel_budget.to_string()),
            ),
            ("maxHeapBytes", JsonValue::Number(self.max_heap_bytes as f64)),
            (
                "maxVirtualAdvanceMs",
                JsonValue::Number(self.max_virtual_advance_ms as f64),
            ),
        ])
    }

    pub fn from_json(j: &JsonValue) -> Result<Self, String> {
        let def = Self::default();
        let parse_u64 = |key: &str, fallback: u64| -> Result<u64, String> {
            match j.get(key) {
                Some(JsonValue::String(s)) => s.parse::<u64>().map_err(|_| format!("invalid {key}")),
                Some(JsonValue::Number(n)) if n.is_finite() && *n >= 0.0 => Ok(*n as u64),
                None => Ok(fallback),
                _ => Err(format!("invalid {key}")),
            }
        };
        Ok(Self {
            initial_now_ms: j
                .get("initialNowMs")
                .and_then(JsonValue::as_i64)
                .unwrap_or(def.initial_now_ms),
            tz_offset_minutes: j
                .get("tzOffsetMinutes")
                .and_then(JsonValue::as_i64)
                .unwrap_or(def.tz_offset_minutes as i64) as i32,
            rng_seed: parse_u64("rngSeed", def.rng_seed)?,
            fuel_budget: parse_u64("fuelBudget", def.fuel_budget)?,
            max_heap_bytes: j
                .get("maxHeapBytes")
                .and_then(JsonValue::as_u64)
                .unwrap_or(def.max_heap_bytes as u64) as usize,
            max_virtual_advance_ms: j
                .get("maxVirtualAdvanceMs")
                .and_then(JsonValue::as_i64)
                .unwrap_or(def.max_virtual_advance_ms),
        })
    }
}

/// Part 1 of witness: reproducible scenario specification independent of recorded responses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Scenario {
    pub code: CodeSpec,
    pub source_sha256: String,
    pub ibc_sha256: String,
    pub host_config: HostConfig,
    pub tool_specs: Vec<ReplayToolSpec>,
    pub initial_host_state: ReplayValue,
}

impl Scenario {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::object([
            ("code", self.code.to_json()),
            ("sourceSha256", JsonValue::String(self.source_sha256.clone())),
            ("ibcSha256", JsonValue::String(self.ibc_sha256.clone())),
            ("hostConfig", self.host_config.to_json()),
            (
                "toolSpecs",
                JsonValue::Array(
                    self.tool_specs
                        .iter()
                        .map(ReplayToolSpec::to_json)
                        .collect(),
                ),
            ),
            ("initialHostState", self.initial_host_state.to_json_tagged()),
        ])
    }

    pub fn from_json(j: &JsonValue) -> Result<Self, String> {
        let code = CodeSpec::from_json(j.get("code").ok_or("missing scenario code")?)?;
        let source_sha256 = j
            .get("sourceSha256")
            .and_then(JsonValue::as_str)
            .ok_or("missing sourceSha256")?
            .to_owned();
        let ibc_sha256 = j
            .get("ibcSha256")
            .and_then(JsonValue::as_str)
            .unwrap_or("")
            .to_owned();
        let host_config = match j.get("hostConfig") {
            Some(hc) => HostConfig::from_json(hc)?,
            None => HostConfig::default(),
        };
        let mut tool_specs = Vec::new();
        if let Some(arr) = j.get("toolSpecs").and_then(JsonValue::as_array) {
            for item in arr {
                tool_specs.push(ReplayToolSpec::from_json(item)?);
            }
        }
        let initial_host_state = match j.get("initialHostState") {
            Some(v) => ReplayValue::from_json_tagged(v)?,
            None => ReplayValue::Null,
        };
        Ok(Self {
            code,
            source_sha256,
            ibc_sha256,
            host_config,
            tool_specs,
            initial_host_state,
        })
    }
}

/// Part 2 of witness: recorded host event journal.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HostJournal {
    pub version: u32,
    pub fidelity: ReplayFidelity,
    pub events: Vec<ReplayEvent>,
}

impl HostJournal {
    pub fn new(fidelity: ReplayFidelity, events: Vec<ReplayEvent>) -> Self {
        Self {
            version: REPLAY_FORMAT_VERSION,
            fidelity,
            events,
        }
    }

    pub fn digest(&self) -> String {
        sha256_hex(self.to_json().to_json_string().as_bytes())
    }

    pub fn to_json(&self) -> JsonValue {
        JsonValue::object([
            ("version", JsonValue::Number(self.version as f64)),
            ("fidelity", self.fidelity.to_json()),
            (
                "events",
                JsonValue::Array(self.events.iter().map(ReplayEvent::to_json).collect()),
            ),
        ])
    }

    pub fn from_json(j: &JsonValue) -> Result<Self, String> {
        let version = j
            .get("version")
            .and_then(JsonValue::as_u64)
            .ok_or("missing journal version")? as u32;
        if version != REPLAY_FORMAT_VERSION {
            return Err(format!(
                "unsupported HostJournal version {version} (expected {REPLAY_FORMAT_VERSION})"
            ));
        }
        let fidelity = ReplayFidelity::from_json(
            j.get("fidelity").ok_or("missing journal fidelity")?,
        )?;
        let arr = j
            .get("events")
            .and_then(JsonValue::as_array)
            .ok_or("missing journal events")?;
        let mut events = Vec::with_capacity(arr.len());
        for ev in arr {
            events.push(ReplayEvent::from_json(ev)?);
        }
        Ok(Self {
            version,
            fidelity,
            events,
        })
    }
}

/// Part 3 of witness: optional expectations (fuel equality is pinned to a specific `ibc_sha256`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expect {
    pub result: Option<ReplayValue>,
    pub error: Option<String>,
    pub host_state: ReplayValue,
    /// Optional `(ibc_sha256, fuel_spent)` — checked ONLY when bytecode hash matches!
    pub fuel_for_ibc: Option<(String, u64)>,
}

impl Expect {
    pub fn to_json(&self) -> JsonValue {
        let mut map = BTreeMap::new();
        map.insert(
            "result".into(),
            self.result
                .as_ref()
                .map_or(JsonValue::Null, ReplayValue::to_json_tagged),
        );
        map.insert(
            "error".into(),
            self.error
                .as_ref()
                .map_or(JsonValue::Null, |s| JsonValue::String(s.clone())),
        );
        map.insert("hostState".into(), self.host_state.to_json_tagged());
        if let Some((ref hash, fuel)) = self.fuel_for_ibc {
            map.insert(
                "fuelForIbc".into(),
                JsonValue::object([
                    ("ibcSha256", JsonValue::String(hash.clone())),
                    ("fuelSpent", JsonValue::Number(fuel as f64)),
                ]),
            );
        }
        JsonValue::Object(map)
    }

    pub fn from_json(j: &JsonValue) -> Result<Self, String> {
        let result = match j.get("result") {
            Some(JsonValue::Null) | None => None,
            Some(v) => Some(ReplayValue::from_json_tagged(v)?),
        };
        let error = j
            .get("error")
            .and_then(JsonValue::as_str)
            .map(ToOwned::to_owned);
        let host_state = match j.get("hostState") {
            Some(v) => ReplayValue::from_json_tagged(v)?,
            None => ReplayValue::Null,
        };
        let fuel_for_ibc = match j.get("fuelForIbc") {
            Some(JsonValue::Object(m)) => {
                let hash = m
                    .get("ibcSha256")
                    .and_then(JsonValue::as_str)
                    .ok_or("missing fuelForIbc.ibcSha256")?
                    .to_owned();
                let fuel = m
                    .get("fuelSpent")
                    .and_then(JsonValue::as_u64)
                    .ok_or("missing fuelForIbc.fuelSpent")?;
                Some((hash, fuel))
            }
            _ => None,
        };
        Ok(Self {
            result,
            error,
            host_state,
            fuel_for_ibc,
        })
    }
}

/// Complete three-part serializable verification witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessArtifact {
    pub scenario: Scenario,
    pub journal: HostJournal,
    pub expect: Option<Expect>,
}

impl WitnessArtifact {
    pub fn to_json(&self) -> JsonValue {
        let mut map = BTreeMap::new();
        map.insert("scenario".into(), self.scenario.to_json());
        map.insert("journal".into(), self.journal.to_json());
        if let Some(ref exp) = self.expect {
            map.insert("expect".into(), exp.to_json());
        }
        JsonValue::Object(map)
    }

    pub fn to_json_string(&self) -> String {
        self.to_json().to_json_string()
    }

    pub fn from_json_str(s: &str) -> Result<Self, String> {
        let j = JsonValue::parse(s)?;
        let scenario = Scenario::from_json(j.get("scenario").ok_or("missing witness scenario")?)?;
        let journal = HostJournal::from_json(j.get("journal").ok_or("missing witness journal")?)?;
        let expect = match j.get("expect") {
            Some(JsonValue::Null) | None => None,
            Some(v) => Some(Expect::from_json(v)?),
        };
        Ok(Self {
            scenario,
            journal,
            expect,
        })
    }
}
