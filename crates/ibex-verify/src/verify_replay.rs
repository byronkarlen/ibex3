//! Verification replay events, fidelity classification, tool specs, and deterministic
//! pseudonymization (`LLP 0018.000 §2.1`).
//!
//! @ref LLP 0018.000#21-library-level-async-host-promise-scheduling--recording-cratesibex-agent — ReplayEvent, ReplayFidelity, ReplayToolSpec & PseudonymRedactor

use ibex_agent::{EffectClass, JsonValue, ReplayValue, sha256_hex};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReplayEvent {
    ClockRead { now_ms: i64 },
    RngDraw { word: u64 },
    TimerFire { timer_id: u32, fired_at_ms: i64 },
    CapInvoke { seq: u64, tool: String, args: ReplayValue },
    SyncCapReturn { seq: u64, ok: bool, value: ReplayValue },
    PromiseSettle {
        seq: u64,
        settled_at_ms: i64,
        fulfilled: bool,
        value: ReplayValue,
    },
    StopAtFuel { fuel_spent: u64, reason: String },
}

/// Capture fidelity classification for a [`ReplayBundle`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum ReplayFidelity {
    /// No tainted/secret payload was altered during capture; offline replay is exact.
    #[default]
    Faithful,
    /// Sensitive strings were deterministically pseudonymized; replay is a transformed test.
    Pseudonymized,
    /// Lossy redaction or non-serializable data occurred; offline replay may diverge.
    Unreplayable { reason: String },
}

impl ReplayFidelity {
    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::Faithful => JsonValue::object([("kind", JsonValue::String("faithful".into()))]),
            Self::Pseudonymized => {
                JsonValue::object([("kind", JsonValue::String("pseudonymized".into()))])
            }
            Self::Unreplayable { reason } => JsonValue::object([
                ("kind", JsonValue::String("unreplayable".into())),
                ("reason", JsonValue::String(reason.clone())),
            ]),
        }
    }

    pub fn from_json(j: &JsonValue) -> Result<Self, String> {
        let kind = j
            .get("kind")
            .and_then(JsonValue::as_str)
            .ok_or("missing ReplayFidelity kind")?;
        match kind {
            "faithful" => Ok(Self::Faithful),
            "pseudonymized" => Ok(Self::Pseudonymized),
            "unreplayable" => Ok(Self::Unreplayable {
                reason: j
                    .get("reason")
                    .and_then(JsonValue::as_str)
                    .unwrap_or("lossy redaction")
                    .to_owned(),
            }),
            other => Err(format!("unknown ReplayFidelity kind '{other}'")),
        }
    }
}

/// Recorded policy metadata for one tool captured inside a [`ReplayBundle`] so offline replay
/// restores real `EffectClass`, taint policy, and async flags instead of fabricating defaults.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayToolSpec {
    pub name: String,
    pub effect: EffectClass,
    pub taints: u64,
    pub forbids_taint: u64,
    pub is_async: bool,
    /// Whether the original tool's `input_schema.type == "object"` (so omitted/`undefined`
    /// arguments coerce to `{}` instead of `null` during offline replay).
    pub expects_object_arg: bool,
}

impl ReplayToolSpec {
    pub fn to_json(&self) -> JsonValue {
        let mut entries = vec![
            ("name", JsonValue::String(self.name.clone())),
            ("effect", JsonValue::String(self.effect.as_str().into())),
            ("taintsHex", JsonValue::String(format!("0x{:x}", self.taints))),
            (
                "forbidsTaintHex",
                JsonValue::String(format!("0x{:x}", self.forbids_taint)),
            ),
            ("isAsync", JsonValue::Bool(self.is_async)),
        ];
        if self.expects_object_arg {
            entries.push(("expectsObjectArg", JsonValue::Bool(true)));
        }
        JsonValue::object(entries)
    }

    pub fn from_json(j: &JsonValue) -> Result<Self, String> {
        let name = j
            .get("name")
            .and_then(JsonValue::as_str)
            .ok_or("missing tool_spec name")?
            .to_owned();
        let effect_s = j
            .get("effect")
            .and_then(JsonValue::as_str)
            .unwrap_or("read");
        let effect = EffectClass::from_str_opt(effect_s)
            .ok_or_else(|| format!("invalid tool_spec effect '{effect_s}'"))?;
        let parse_hex = |k: &str| -> Result<u64, String> {
            match j.get(k) {
                Some(JsonValue::String(s)) => {
                    let raw = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")).unwrap_or(s);
                    u64::from_str_radix(raw, 16).map_err(|_| format!("invalid {k}"))
                }
                None | Some(JsonValue::Null) => Ok(0),
                _ => Err(format!("invalid {k}")),
            }
        };
        let is_async = match j.get("isAsync") {
            None | Some(JsonValue::Null) => false,
            Some(JsonValue::Bool(b)) => *b,
            _ => return Err("invalid tool_spec isAsync".into()),
        };
        let expects_object_arg = match j.get("expectsObjectArg") {
            None | Some(JsonValue::Null) => false,
            Some(JsonValue::Bool(b)) => *b,
            _ => return Err("invalid tool_spec expectsObjectArg".into()),
        };
        Ok(Self {
            name,
            effect,
            taints: parse_hex("taintsHex")?,
            forbids_taint: parse_hex("forbidsTaintHex")?,
            is_async,
            expects_object_arg,
        })
    }
}

/// Deterministic, format-preserving pseudonymizer keyed by a salt so identical secret strings map
/// to identical format-compatible tokens within a capture (preserving equality & format checks).
#[derive(Clone, Debug)]
pub struct PseudonymRedactor {
    salt: String,
    patterns: Vec<String>,
}

impl PseudonymRedactor {
    pub fn new(salt: impl Into<String>, patterns: Vec<String>) -> Self {
        Self {
            salt: salt.into(),
            patterns,
        }
    }

    /// Deterministically map `secret` to a format-preserving pseudonym (email, UUID, prefixed token,
    /// or generic alphanumeric token) keyed by `self.salt`.
    pub fn pseudonymize_token(&self, secret: &str) -> String {
        let digest = sha256_hex(format!("{}:{secret}", self.salt).as_bytes());
        if let Some((local, domain)) = secret.split_once('@')
            && !local.is_empty()
            && domain.contains('.')
        {
            return format!("user_{}@example.invalid", &digest[..10]);
        }
        if secret.len() == 36
            && secret.as_bytes()[8] == b'-'
            && secret.as_bytes()[13] == b'-'
            && secret.as_bytes()[18] == b'-'
            && secret.as_bytes()[23] == b'-'
        {
            return format!(
                "{}-{}-{}-{}-{}",
                &digest[0..8],
                &digest[8..12],
                &digest[12..16],
                &digest[16..20],
                &digest[20..32]
            );
        }
        for prefix in ["sk_", "pk_", "tok_", "key_", "Bearer "] {
            if secret.starts_with(prefix) {
                let body_len = secret.len().saturating_sub(prefix.len()).clamp(8, 32);
                return format!("{prefix}{}", &digest[..body_len]);
            }
        }
        let target_len = secret.len().clamp(8, 24);
        format!("ps_{}", &digest[..target_len.saturating_sub(3).max(5)])
    }

    /// Replace every configured pattern occurrence (or the entire value when `patterns` is empty)
    /// with its deterministic pseudonym, returning `(transformed, did_change)`.
    pub fn transform_str(&self, input: &str) -> (String, bool) {
        if self.patterns.is_empty() {
            if input.is_empty() {
                return (String::new(), false);
            }
            return (self.pseudonymize_token(input), true);
        }
        let mut out = input.to_owned();
        let mut changed = false;
        for pat in &self.patterns {
            if !pat.is_empty() && out.contains(pat.as_str()) {
                let rep = self.pseudonymize_token(pat);
                out = out.replace(pat.as_str(), &rep);
                changed = true;
            }
        }
        (out, changed)
    }

    pub fn transform_replay_value(&self, val: &ReplayValue) -> (ReplayValue, bool) {
        match val {
            ReplayValue::String(s) => {
                let (ns, ch) = self.transform_str(s);
                (ReplayValue::String(ns), ch)
            }
            ReplayValue::Array(items) => {
                let mut changed = false;
                let out = items
                    .iter()
                    .map(|it| {
                        let (nv, ch) = self.transform_replay_value(it);
                        changed |= ch;
                        nv
                    })
                    .collect();
                (ReplayValue::Array(out), changed)
            }
            ReplayValue::Object(entries) => {
                let mut changed = false;
                let out = entries
                    .iter()
                    .map(|(k, v)| {
                        let (nk, kch) = if self.patterns.is_empty() {
                            (k.clone(), false)
                        } else {
                            self.transform_str(k)
                        };
                        let (nv, ch) = self.transform_replay_value(v);
                        changed |= kch | ch;
                        (nk, nv)
                    })
                    .collect();
                (ReplayValue::Object(out), changed)
            }
            other => (other.clone(), false),
        }
    }

    /// Transform a tainted string under `record_tainted_outputs == false`.
    /// Returns `(transformed, pseudonymized, lossy)` — any unmatched non-empty tainted string falls
    /// back to `[REDACTED:TAINTED]` with `lossy = true` so tainted secrets never leak verbatim.
    pub fn transform_str_tainted(&self, input: &str) -> (String, bool, bool) {
        if input.is_empty() {
            return (String::new(), false, false);
        }
        let (out, ch) = self.transform_str(input);
        if ch {
            (out, true, false)
        } else {
            ("[REDACTED:TAINTED]".to_owned(), false, true)
        }
    }

    /// Transform a tainted [`ReplayValue`] under `record_tainted_outputs == false`.
    /// Returns `(transformed, pseudonymized, lossy)`.
    pub fn transform_replay_value_tainted(&self, val: &ReplayValue) -> (ReplayValue, bool, bool) {
        match val {
            ReplayValue::String(s) => {
                let (ns, pseudo, lossy) = self.transform_str_tainted(s);
                (ReplayValue::String(ns), pseudo, lossy)
            }
            ReplayValue::Bytes(b) if !b.is_empty() => (
                ReplayValue::String("[REDACTED:TAINTED]".into()),
                false,
                true,
            ),
            ReplayValue::Array(items) => {
                let (mut pseudo, mut lossy) = (false, false);
                let out = items
                    .iter()
                    .map(|it| {
                        let (nv, p, l) = self.transform_replay_value_tainted(it);
                        pseudo |= p;
                        lossy |= l;
                        nv
                    })
                    .collect();
                (ReplayValue::Array(out), pseudo, lossy)
            }
            ReplayValue::Object(entries) => {
                let (mut pseudo, mut lossy) = (false, false);
                let out = entries
                    .iter()
                    .map(|(k, v)| {
                        let (nk, kch) = if self.patterns.is_empty() {
                            (k.clone(), false)
                        } else {
                            self.transform_str(k)
                        };
                        let (nv, p, l) = self.transform_replay_value_tainted(v);
                        pseudo |= kch | p;
                        lossy |= l;
                        (nk, nv)
                    })
                    .collect();
                (ReplayValue::Object(out), pseudo, lossy)
            }
            other => (other.clone(), false, false),
        }
    }
}

const MAX_SAFE_JSON_U64: u64 = 1u64 << 53;
const MAX_SAFE_JSON_I64: i64 = 1i64 << 53;

fn encode_u64_json(n: u64) -> JsonValue {
    if n <= MAX_SAFE_JSON_U64 {
        JsonValue::Number(n as f64)
    } else {
        JsonValue::String(n.to_string())
    }
}

fn encode_i64_json(n: i64) -> JsonValue {
    if (-MAX_SAFE_JSON_I64..=MAX_SAFE_JSON_I64).contains(&n) {
        JsonValue::Number(n as f64)
    } else {
        JsonValue::String(n.to_string())
    }
}

fn parse_u64_json(v: &JsonValue, field: &str) -> Result<u64, String> {
    match v {
        JsonValue::String(s) => s
            .parse::<u64>()
            .map_err(|_| format!("invalid {field} u64 string")),
        JsonValue::Number(n) if n.is_finite() && n.fract() == 0.0 && *n >= 0.0 && *n <= (MAX_SAFE_JSON_U64 as f64) => {
            Ok(*n as u64)
        }
        _ => Err(format!("invalid {field}")),
    }
}

fn parse_i64_json(v: &JsonValue, field: &str) -> Result<i64, String> {
    match v {
        JsonValue::String(s) => s
            .parse::<i64>()
            .map_err(|_| format!("invalid {field} i64 string")),
        JsonValue::Number(n)
            if n.is_finite()
                && n.fract() == 0.0
                && *n >= -(MAX_SAFE_JSON_I64 as f64)
                && *n <= (MAX_SAFE_JSON_I64 as f64) =>
        {
            Ok(*n as i64)
        }
        _ => Err(format!("invalid {field}")),
    }
}

impl ReplayEvent {
    pub fn to_json(&self) -> JsonValue {
        match self {
            Self::ClockRead { now_ms } => JsonValue::object([
                ("kind", JsonValue::String("clock".into())),
                ("nowMs", encode_i64_json(*now_ms)),
            ]),
            Self::RngDraw { word } => JsonValue::object([
                ("kind", JsonValue::String("rng".into())),
                ("word", JsonValue::String(format!("{word:016x}"))),
            ]),
            Self::TimerFire {
                timer_id,
                fired_at_ms,
            } => JsonValue::object([
                ("kind", JsonValue::String("timer".into())),
                ("timerId", JsonValue::Number(*timer_id as f64)),
                ("firedAtMs", encode_i64_json(*fired_at_ms)),
            ]),
            Self::CapInvoke { seq, tool, args } => JsonValue::object([
                ("kind", JsonValue::String("cap_invoke".into())),
                ("seq", encode_u64_json(*seq)),
                ("tool", JsonValue::String(tool.clone())),
                ("args", args.to_json_tagged()),
            ]),
            Self::SyncCapReturn { seq, ok, value } => JsonValue::object([
                ("kind", JsonValue::String("sync_cap_return".into())),
                ("seq", encode_u64_json(*seq)),
                ("ok", JsonValue::Bool(*ok)),
                ("value", value.to_json_tagged()),
            ]),
            Self::PromiseSettle {
                seq,
                settled_at_ms,
                fulfilled,
                value,
            } => JsonValue::object([
                ("kind", JsonValue::String("promise_settle".into())),
                ("seq", encode_u64_json(*seq)),
                ("settledAtMs", encode_i64_json(*settled_at_ms)),
                ("fulfilled", JsonValue::Bool(*fulfilled)),
                ("value", value.to_json_tagged()),
            ]),
            Self::StopAtFuel { fuel_spent, reason } => JsonValue::object([
                ("kind", JsonValue::String("stop".into())),
                ("fuelSpent", encode_u64_json(*fuel_spent)),
                ("reason", JsonValue::String(reason.clone())),
            ]),
        }
    }

    pub fn from_json(j: &JsonValue) -> Result<Self, String> {
        let kind = j
            .get("kind")
            .and_then(JsonValue::as_str)
            .ok_or("missing ReplayEvent kind")?;
        match kind {
            "clock" => Ok(Self::ClockRead {
                now_ms: parse_i64_json(j.get("nowMs").ok_or("missing clock nowMs")?, "nowMs")?,
            }),
            "rng" => {
                let hex = j
                    .get("word")
                    .and_then(JsonValue::as_str)
                    .ok_or("missing rng word")?;
                let word = u64::from_str_radix(hex, 16).map_err(|_| "invalid rng hex")?;
                Ok(Self::RngDraw { word })
            }
            "timer" => {
                let tid_u64 = parse_u64_json(
                    j.get("timerId").ok_or("missing timerId")?,
                    "timerId",
                )?;
                let timer_id =
                    u32::try_from(tid_u64).map_err(|_| "timerId out of u32 range")?;
                Ok(Self::TimerFire {
                    timer_id,
                    fired_at_ms: parse_i64_json(
                        j.get("firedAtMs").ok_or("missing firedAtMs")?,
                        "firedAtMs",
                    )?,
                })
            }
            "cap_invoke" => Ok(Self::CapInvoke {
                seq: parse_u64_json(j.get("seq").ok_or("missing seq")?, "seq")?,
                tool: j
                    .get("tool")
                    .and_then(JsonValue::as_str)
                    .ok_or("missing tool")?
                    .to_owned(),
                args: ReplayValue::from_json_tagged(j.get("args").ok_or("missing args")?)?,
            }),
            "sync_cap_return" => Ok(Self::SyncCapReturn {
                seq: parse_u64_json(j.get("seq").ok_or("missing seq")?, "seq")?,
                ok: j.get("ok").and_then(JsonValue::as_bool).ok_or("missing ok")?,
                value: ReplayValue::from_json_tagged(j.get("value").ok_or("missing value")?)?,
            }),
            "promise_settle" => Ok(Self::PromiseSettle {
                seq: parse_u64_json(j.get("seq").ok_or("missing seq")?, "seq")?,
                settled_at_ms: parse_i64_json(
                    j.get("settledAtMs").ok_or("missing settledAtMs")?,
                    "settledAtMs",
                )?,
                fulfilled: j
                    .get("fulfilled")
                    .and_then(JsonValue::as_bool)
                    .ok_or("missing fulfilled")?,
                value: ReplayValue::from_json_tagged(j.get("value").ok_or("missing value")?)?,
            }),
            "stop" => Ok(Self::StopAtFuel {
                fuel_spent: parse_u64_json(
                    j.get("fuelSpent").ok_or("missing fuelSpent")?,
                    "fuelSpent",
                )?,
                reason: j
                    .get("reason")
                    .and_then(JsonValue::as_str)
                    .ok_or("missing reason")?
                    .to_owned(),
            }),
            other => Err(format!("unknown ReplayEvent kind '{other}'")),
        }
    }
}
