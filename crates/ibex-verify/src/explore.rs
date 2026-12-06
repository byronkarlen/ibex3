//! Domain-faithful schema-driven adversarial input exploration & guest runtime contracts
//! (`LLP 0018.004 §2.3`).
//!
//! Strictly preserves each schema's true value domain:
//! - [`ValueDomain::JsonSchema`]: JSON-valid finite numbers only (`json.rs:634`), respecting
//!   `minimum`/`maximum`/`enum`/`required`/`properties`/`items`.
//! - [`ValueDomain::ContractShape`]: full IEEE-754 `f64` including `-0.0`, `NaN`, `±Infinity`,
//!   `±(2^53-1)`, `2^53` (`ibex-seam/src/lib.rs:1020`).
//! - [`ValueDomain::BoundaryType`]: TypeScript runtime semantics (`typeof === "number"`).
//!
//! Evaluates lightweight guest contracts (`ibex.requires`, `ibex.ensures`, `ibex.invariant`) plus
//! `0018.001` quiescence on clean uninstrumented `.ibc`, shrinks counterexamples via `ddmin`, and
//! optionally runs a separate `--check-boundaries` truth pass without ever comparing fuel across them.
//!
//! @ref LLP 0018.004#23-domain-faithful-schema-adversarial-explorer-cratesibex-verifysrcexplorers — SchemaExplorer & domain-faithful synthesis

use crate::hygiene::{HygieneConfig, check_quiescence};
use crate::report::{Finding, Severity, SourceSpan};
use crate::scenario::WitnessArtifact;
use crate::shrink::shrink_replay_value;
use crate::sim::Xoshiro256Ss;
use crate::world::{TestWorld, TrialOptions, TurnRecord, replay_value_to_json};
use crate::verify_rt::{FifoSchedulePolicy, JsonValue, ReplayValue, TurnError, validate_json_schema};
use ibex_compile::{BoundaryCastScope, BoundaryType};
use ibex_seam::ContractShape;

/// Source schema domain whose exact value semantics govern input synthesis & shrinking.
#[derive(Clone, Debug)]
pub enum ValueDomain {
    JsonSchema(JsonValue),
    ContractShape(ContractShape),
    BoundaryType(BoundaryType),
}

/// Configuration for [`explore_domain`].
#[derive(Clone, Debug)]
pub struct ExploreConfig {
    pub seed: u64,
    pub max_trials: usize,
    pub shrink_budget: usize,
    pub check_hygiene: bool,
    pub hygiene_config: HygieneConfig,
    /// Permit guest throws that are NOT `IBEX_CONTRACT_VIOLATION` or `IBEX_REQUIRES_FAILED`
    /// (default `false`: uncaught exceptions count as failures).
    pub allow_throws: bool,
    /// Also run a separate `--check-boundaries` truth pass on the generated inputs.
    pub run_boundary_truth_pass: bool,
    pub boundary_cast_scope: BoundaryCastScope,
}

impl Default for ExploreConfig {
    fn default() -> Self {
        Self {
            seed: 0x243f_6a88_85a3_08d3,
            max_trials: 128,
            shrink_budget: 96,
            check_hygiene: true,
            hygiene_config: HygieneConfig::default(),
            allow_throws: false,
            run_boundary_truth_pass: false,
            boundary_cast_scope: BoundaryCastScope::TrustBoundaries,
        }
    }
}

/// Summary of [`explore_domain`].
#[derive(Clone, Debug)]
pub struct ExploreReport {
    pub trials_run: usize,
    pub discarded_requires: usize,
    pub total_fuel: u64,
    pub minimal_counterexample: Option<ReplayValue>,
    pub findings: Vec<Finding>,
}

const ADVERSARIAL_JSON_NUMBERS: &[f64] = &[
    0.0,
    1.0,
    -1.0,
    0.5,
    -0.5,
    1e-9,
    42.0,
    2147483647.0,
    -2147483648.0,
    9_007_199_254_740_991.0,
    -9_007_199_254_740_991.0,
    9_007_199_254_740_992.0,
];

const ADVERSARIAL_IEEE_NUMBERS: &[f64] = &[
    f64::NAN,
    f64::INFINITY,
    f64::NEG_INFINITY,
    0.0,
    -0.0,
    1.0,
    -1.0,
    0.5,
    -0.5,
    9_007_199_254_740_991.0,
    -9_007_199_254_740_991.0,
    9_007_199_254_740_992.0,
    f64::MIN_POSITIVE,
];

const ADVERSARIAL_STRINGS: &[&str] = &[
    "",
    " ",
    "0",
    "true",
    "null",
    "__proto__",
    "constructor",
    "toString",
    "a\0b",
    "hello\nworld",
    "café 🚀 日本語",
    "\"quoted\"\\slash",
];

fn clamp_json_num(schema: &JsonValue, n: f64) -> Option<f64> {
    if !n.is_finite() {
        return None;
    }
    let min = schema.get("minimum").and_then(JsonValue::as_f64);
    let max = schema.get("maximum").and_then(JsonValue::as_f64);
    let is_int = schema.get("type").and_then(JsonValue::as_str) == Some("integer");
    let lo_eff = if is_int { min.map(f64::ceil) } else { min };
    let hi_eff = if is_int { max.map(f64::floor) } else { max };
    if let (Some(lo), Some(hi)) = (lo_eff, hi_eff)
        && lo > hi
    {
        return None;
    }
    let mut v = if is_int { n.trunc() } else { n };
    if let Some(lo) = lo_eff
        && v < lo
    {
        v = lo;
    }
    if let Some(hi) = hi_eff
        && v > hi
    {
        v = hi;
    }
    if lo_eff.is_some_and(|lo| v < lo) || hi_eff.is_some_and(|hi| v > hi) {
        return None;
    }
    // Avoid -0.0 in JSON domain (JSON cannot distinguish -0 from 0).
    if v == 0.0 {
        v = 0.0;
    }
    Some(v)
}

fn schema_with_single_type(schema: &JsonValue, ty: &str) -> JsonValue {
    match schema {
        JsonValue::Object(map) => {
            let mut copy = map.clone();
            copy.insert("type".to_owned(), JsonValue::String(ty.to_owned()));
            JsonValue::Object(copy)
        }
        _ => JsonValue::object([("type", JsonValue::String(ty.to_owned()))]),
    }
}

/// Deterministically synthesize domain-faithful adversarial corner cases for `domain`.
pub fn generate_adversarial_corpus(domain: &ValueDomain) -> Vec<ReplayValue> {
    match domain {
        ValueDomain::JsonSchema(schema) => gen_json_schema_corners(schema, 0),
        ValueDomain::ContractShape(shape) => gen_contract_corners(shape, 0),
        ValueDomain::BoundaryType(ty) => gen_boundary_corners(ty, 0),
    }
}

fn gen_json_schema_corners(schema: &JsonValue, depth: usize) -> Vec<ReplayValue> {
    if depth > 4 {
        return vec![ReplayValue::Null];
    }
    if let Some(en) = schema.get("enum").and_then(JsonValue::as_array) {
        return en.iter().map(ReplayValue::from_json).collect();
    }
    if let Some(type_arr) = schema.get("type").and_then(JsonValue::as_array) {
        let mut out = Vec::new();
        for t in type_arr {
            if let Some(ts) = t.as_str() {
                let arm = schema_with_single_type(schema, ts);
                for cand in gen_json_schema_corners(&arm, depth + 1) {
                    if !out.contains(&cand) {
                        out.push(cand);
                    }
                }
            }
        }
        return out;
    }
    match schema.get("type").and_then(JsonValue::as_str) {
        Some("null") => vec![ReplayValue::Null],
        Some("boolean") => vec![ReplayValue::Bool(false), ReplayValue::Bool(true)],
        Some("number") | Some("integer") => {
            let mut out = Vec::new();
            if let Some(lo) = schema.get("minimum").and_then(JsonValue::as_f64)
                && let Some(v) = clamp_json_num(schema, lo)
            {
                out.push(ReplayValue::NumberBits(v.to_bits()));
            }
            if let Some(hi) = schema.get("maximum").and_then(JsonValue::as_f64)
                && let Some(v) = clamp_json_num(schema, hi)
            {
                out.push(ReplayValue::NumberBits(v.to_bits()));
            }
            for &n in ADVERSARIAL_JSON_NUMBERS {
                if let Some(v) = clamp_json_num(schema, n) {
                    let rv = ReplayValue::NumberBits(v.to_bits());
                    if !out.contains(&rv) {
                        out.push(rv);
                    }
                }
            }
            if out.is_empty() {
                out.push(ReplayValue::NumberBits(0.0f64.to_bits()));
            }
            out
        }
        Some("string") => {
            let min_len = schema
                .get("minLength")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0) as usize;
            let max_len = schema
                .get("maxLength")
                .and_then(JsonValue::as_u64)
                .map(|v| v as usize);
            let mut out: Vec<ReplayValue> = ADVERSARIAL_STRINGS
                .iter()
                .filter(|s| {
                    let n = s.chars().count();
                    n >= min_len && max_len.is_none_or(|mx| n <= mx)
                })
                .map(|s| ReplayValue::String((*s).to_owned()))
                .collect();
            if out.is_empty() {
                let len = min_len.min(max_len.unwrap_or(min_len.max(1)));
                out.push(ReplayValue::String("a".repeat(len)));
            }
            out
        }
        Some("array") => {
            let item_schema = schema
                .get("items")
                .cloned()
                .unwrap_or_else(|| JsonValue::object([("type", JsonValue::String("number".into()))]));
            let min_items = schema
                .get("minItems")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0) as usize;
            let max_items = schema
                .get("maxItems")
                .and_then(JsonValue::as_u64)
                .map(|v| v as usize);
            let elem_corners = gen_json_schema_corners(&item_schema, depth + 1);
            let mut out = Vec::new();
            if min_items == 0 {
                out.push(ReplayValue::Array(Vec::new()));
            }
            if min_items <= 1 && max_items.is_none_or(|mx| mx >= 1) {
                for e in elem_corners.iter().take(6) {
                    out.push(ReplayValue::Array(vec![e.clone()]));
                }
            }
            let target_len = min_items.max(2).min(max_items.unwrap_or(min_items.max(4)));
            if target_len >= min_items && !elem_corners.is_empty() {
                let mut arr = Vec::with_capacity(target_len);
                for i in 0..target_len {
                    arr.push(elem_corners[i % elem_corners.len()].clone());
                }
                out.push(ReplayValue::Array(arr));
            }
            out
        }
        Some("object") => {
            let props = schema
                .get("properties")
                .and_then(JsonValue::as_object);
            let Some(props) = props else {
                return vec![
                    ReplayValue::Object(Vec::new()),
                    ReplayValue::Object(vec![("a".into(), ReplayValue::NumberBits(1.0f64.to_bits()))]),
                ];
            };
            let required: Vec<&str> = schema
                .get("required")
                .and_then(JsonValue::as_array)
                .map(|arr| arr.iter().filter_map(JsonValue::as_str).collect())
                .unwrap_or_default();

            let mut field_options: Vec<(String, bool, Vec<ReplayValue>)> = Vec::new();
            for (k, sub) in props {
                let req = required.contains(&k.as_str());
                let corners = gen_json_schema_corners(sub, depth + 1);
                field_options.push((k.clone(), req, corners));
            }

            // Base minimal object with all required fields set to corner[0].
            let base: Vec<(String, ReplayValue)> = field_options
                .iter()
                .map(|(k, _, cs)| (k.clone(), cs.first().cloned().unwrap_or(ReplayValue::Null)))
                .collect();
            let mut out = vec![ReplayValue::Object(base.clone())];

            // Omit optional fields case.
            let req_only: Vec<(String, ReplayValue)> = field_options
                .iter()
                .filter(|(_, req, _)| *req)
                .map(|(k, _, cs)| (k.clone(), cs.first().cloned().unwrap_or(ReplayValue::Null)))
                .collect();
            if req_only.len() < base.len() {
                out.push(ReplayValue::Object(req_only));
            }

            // Vary each field independently across its adversarial corners!
            for (fi, (k, _, cs)) in field_options.iter().enumerate() {
                for cand in cs.iter().skip(1).take(6) {
                    let mut variant = base.clone();
                    variant[fi] = (k.clone(), cand.clone());
                    out.push(ReplayValue::Object(variant));
                }
            }
            out
        }
        _ => vec![
            ReplayValue::Null,
            ReplayValue::Bool(false),
            ReplayValue::NumberBits(0.0f64.to_bits()),
            ReplayValue::String(String::new()),
        ],
    }
}

fn gen_contract_corners(shape: &ContractShape, depth: usize) -> Vec<ReplayValue> {
    if depth > 4 {
        return vec![ReplayValue::Null];
    }
    match shape {
        ContractShape::Number => ADVERSARIAL_IEEE_NUMBERS
            .iter()
            .map(|n| ReplayValue::NumberBits(n.to_bits()))
            .collect(),
        ContractShape::Bool => vec![ReplayValue::Bool(false), ReplayValue::Bool(true)],
        ContractShape::String => ADVERSARIAL_STRINGS
            .iter()
            .map(|s| ReplayValue::String((*s).to_owned()))
            .collect(),
        ContractShape::Unit => vec![ReplayValue::Undefined],
        ContractShape::Option(inner) => {
            let mut out = vec![ReplayValue::Null];
            out.extend(gen_contract_corners(inner, depth + 1).into_iter().take(8));
            out
        }
        ContractShape::List(elem) => {
            let elems = gen_contract_corners(elem, depth + 1);
            let mut out = vec![ReplayValue::Array(Vec::new())];
            for e in elems.iter().take(6) {
                out.push(ReplayValue::Array(vec![e.clone()]));
            }
            if elems.len() >= 2 {
                out.push(ReplayValue::Array(elems.iter().take(4).cloned().collect()));
            }
            out
        }
        ContractShape::Record(fields) => {
            let field_cs: Vec<(String, Vec<ReplayValue>)> = fields
                .iter()
                .map(|(k, s)| (k.clone(), gen_contract_corners(s, depth + 1)))
                .collect();
            let base: Vec<(String, ReplayValue)> = field_cs
                .iter()
                .map(|(k, cs)| (k.clone(), cs.first().cloned().unwrap_or(ReplayValue::Null)))
                .collect();
            let mut out = vec![ReplayValue::Object(base.clone())];
            for (fi, (k, cs)) in field_cs.iter().enumerate() {
                for cand in cs.iter().skip(1).take(6) {
                    let mut v = base.clone();
                    v[fi] = (k.clone(), cand.clone());
                    out.push(ReplayValue::Object(v));
                }
            }
            out
        }
    }
}

fn gen_boundary_corners(ty: &BoundaryType, depth: usize) -> Vec<ReplayValue> {
    if depth > 4 {
        return vec![ReplayValue::Null];
    }
    match ty {
        BoundaryType::String => ADVERSARIAL_STRINGS
            .iter()
            .map(|s| ReplayValue::String((*s).to_owned()))
            .collect(),
        BoundaryType::Number => ADVERSARIAL_IEEE_NUMBERS
            .iter()
            .map(|n| ReplayValue::NumberBits(n.to_bits()))
            .collect(),
        BoundaryType::Boolean => vec![ReplayValue::Bool(false), ReplayValue::Bool(true)],
        BoundaryType::Null => vec![ReplayValue::Null],
        BoundaryType::Undefined | BoundaryType::Void => vec![ReplayValue::Undefined],
        BoundaryType::BigInt => vec![
            ReplayValue::BigInt("0".into()),
            ReplayValue::BigInt("1".into()),
            ReplayValue::BigInt("-1".into()),
            ReplayValue::BigInt("9007199254740993".into()),
        ],
        BoundaryType::Symbol => Vec::new(),
        BoundaryType::LiteralString(s) => vec![ReplayValue::String(s.clone())],
        BoundaryType::LiteralNumber(n) => vec![ReplayValue::NumberBits(n.to_bits())],
        BoundaryType::LiteralBool(b) => vec![ReplayValue::Bool(*b)],
        BoundaryType::Array(elem) => {
            let es = gen_boundary_corners(elem, depth + 1);
            let mut out = vec![ReplayValue::Array(Vec::new())];
            for e in es.iter().take(6) {
                out.push(ReplayValue::Array(vec![e.clone()]));
            }
            out
        }
        BoundaryType::Tuple(elems) => {
            let parts: Vec<ReplayValue> = elems
                .iter()
                .map(|t| {
                    gen_boundary_corners(t, depth + 1)
                        .into_iter()
                        .next()
                        .unwrap_or(ReplayValue::Undefined)
                })
                .collect();
            vec![ReplayValue::Array(parts)]
        }
        BoundaryType::Object(fields) => {
            let field_cs: Vec<(String, bool, Vec<ReplayValue>)> = fields
                .iter()
                .map(|f| (f.name.clone(), f.optional, gen_boundary_corners(&f.ty, depth + 1)))
                .collect();
            let base: Vec<(String, ReplayValue)> = field_cs
                .iter()
                .map(|(k, _, cs)| (k.clone(), cs.first().cloned().unwrap_or(ReplayValue::Null)))
                .collect();
            let mut out = vec![ReplayValue::Object(base.clone())];
            for (fi, (k, _, cs)) in field_cs.iter().enumerate() {
                for cand in cs.iter().skip(1).take(5) {
                    let mut v = base.clone();
                    v[fi] = (k.clone(), cand.clone());
                    out.push(ReplayValue::Object(v));
                }
            }
            out
        }
        BoundaryType::Union(arms) => {
            let mut out = Vec::new();
            for arm in arms {
                out.extend(gen_boundary_corners(arm, depth + 1).into_iter().take(4));
            }
            out
        }
    }
}

fn gen_random_value(domain: &ValueDomain, rng: &mut Xoshiro256Ss, depth: usize) -> ReplayValue {
    if depth > 4 {
        return ReplayValue::Null;
    }
    match domain {
        ValueDomain::JsonSchema(schema) => gen_random_json_schema(schema, rng, depth),
        ValueDomain::ContractShape(shape) => gen_random_contract(shape, rng, depth),
        ValueDomain::BoundaryType(ty) => gen_random_boundary(ty, rng, depth),
    }
}

fn gen_random_json_schema(schema: &JsonValue, rng: &mut Xoshiro256Ss, depth: usize) -> ReplayValue {
    if depth > 4 {
        return ReplayValue::Null;
    }
    if let Some(en) = schema.get("enum").and_then(JsonValue::as_array)
        && !en.is_empty()
    {
        return ReplayValue::from_json(&en[rng.next_usize(en.len())]);
    }
    if let Some(type_arr) = schema.get("type").and_then(JsonValue::as_array) {
        let arms: Vec<&str> = type_arr.iter().filter_map(JsonValue::as_str).collect();
        if !arms.is_empty() {
            let pick = arms[rng.next_usize(arms.len())];
            let arm = schema_with_single_type(schema, pick);
            return gen_random_json_schema(&arm, rng, depth + 1);
        }
    }
    match schema.get("type").and_then(JsonValue::as_str) {
        Some("null") => ReplayValue::Null,
        Some("boolean") => ReplayValue::Bool((rng.next_u64() & 1) == 1),
        Some("number") | Some("integer") => {
            let raw = if (rng.next_u64() & 3) == 0 {
                ADVERSARIAL_JSON_NUMBERS[rng.next_usize(ADVERSARIAL_JSON_NUMBERS.len())]
            } else {
                let (lo, hi) = match (
                    schema.get("minimum").and_then(JsonValue::as_f64),
                    schema.get("maximum").and_then(JsonValue::as_f64),
                ) {
                    (Some(a), Some(b)) => (a, b),
                    (Some(a), None) => (a, a + 2000.0),
                    (None, Some(b)) => (b - 2000.0, b),
                    (None, None) => (-1000.0, 1000.0),
                };
                let frac = (rng.next_u64() as f64) / (u64::MAX as f64);
                lo + frac * (hi - lo)
            };
            let v = clamp_json_num(schema, raw).unwrap_or(0.0);
            ReplayValue::NumberBits(v.to_bits())
        }
        Some("string") => {
            let min_len = schema
                .get("minLength")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0) as usize;
            let max_len = schema
                .get("maxLength")
                .and_then(JsonValue::as_u64)
                .map(|v| v as usize);
            let valid_adv: Vec<&str> = ADVERSARIAL_STRINGS
                .iter()
                .copied()
                .filter(|s| {
                    let n = s.chars().count();
                    n >= min_len && max_len.is_none_or(|mx| n <= mx)
                })
                .collect();
            if !valid_adv.is_empty() && (rng.next_u64() & 1) == 0 {
                ReplayValue::String(valid_adv[rng.next_usize(valid_adv.len())].to_owned())
            } else {
                let hi = max_len.unwrap_or(min_len.saturating_add(16)).max(min_len);
                let span = hi.saturating_sub(min_len).min(32);
                let len = min_len + if span > 0 { rng.next_usize(span + 1) } else { 0 };
                let mut s = String::with_capacity(len);
                for _ in 0..len {
                    let ch = (b'a' + (rng.next_usize(26) as u8)) as char;
                    s.push(ch);
                }
                ReplayValue::String(s)
            }
        }
        Some("array") => {
            let item = schema
                .get("items")
                .cloned()
                .unwrap_or_else(|| JsonValue::object([("type", JsonValue::String("number".into()))]));
            let min_items = schema
                .get("minItems")
                .and_then(JsonValue::as_u64)
                .unwrap_or(0) as usize;
            let max_items = schema
                .get("maxItems")
                .and_then(JsonValue::as_u64)
                .map(|v| v as usize);
            let hi = max_items.unwrap_or(min_items.saturating_add(5)).max(min_items);
            let span = hi.saturating_sub(min_items).min(8);
            let len = min_items + if span > 0 { rng.next_usize(span + 1) } else { 0 };
            ReplayValue::Array(
                (0..len)
                    .map(|_| gen_random_json_schema(&item, rng, depth + 1))
                    .collect(),
            )
        }
        Some("object") => {
            let Some(props) = schema.get("properties").and_then(JsonValue::as_object) else {
                return ReplayValue::Object(Vec::new());
            };
            let required: Vec<&str> = schema
                .get("required")
                .and_then(JsonValue::as_array)
                .map(|a| a.iter().filter_map(JsonValue::as_str).collect())
                .unwrap_or_default();
            let mut entries = Vec::new();
            for (k, sub) in props {
                let req = required.contains(&k.as_str());
                if req || (rng.next_u64() & 3) != 0 {
                    entries.push((k.clone(), gen_random_json_schema(sub, rng, depth + 1)));
                }
            }
            ReplayValue::Object(entries)
        }
        _ => ReplayValue::Null,
    }
}

fn gen_random_contract(shape: &ContractShape, rng: &mut Xoshiro256Ss, depth: usize) -> ReplayValue {
    if depth > 4 {
        return ReplayValue::Null;
    }
    match shape {
        ContractShape::Number => {
            if (rng.next_u64() & 1) == 0 {
                let n = ADVERSARIAL_IEEE_NUMBERS[rng.next_usize(ADVERSARIAL_IEEE_NUMBERS.len())];
                ReplayValue::NumberBits(n.to_bits())
            } else {
                let v = ((rng.next_u64() % 2001) as f64) - 1000.0;
                ReplayValue::NumberBits(v.to_bits())
            }
        }
        ContractShape::Bool => ReplayValue::Bool((rng.next_u64() & 1) == 1),
        ContractShape::String => {
            ReplayValue::String(
                ADVERSARIAL_STRINGS[rng.next_usize(ADVERSARIAL_STRINGS.len())].to_owned(),
            )
        }
        ContractShape::Unit => ReplayValue::Undefined,
        ContractShape::Option(inner) => {
            if (rng.next_u64() & 3) == 0 {
                ReplayValue::Null
            } else {
                gen_random_contract(inner, rng, depth + 1)
            }
        }
        ContractShape::List(elem) => {
            let len = rng.next_usize(6);
            ReplayValue::Array(
                (0..len)
                    .map(|_| gen_random_contract(elem, rng, depth + 1))
                    .collect(),
            )
        }
        ContractShape::Record(fields) => ReplayValue::Object(
            fields
                .iter()
                .map(|(k, s)| (k.clone(), gen_random_contract(s, rng, depth + 1)))
                .collect(),
        ),
    }
}

fn gen_random_boundary(ty: &BoundaryType, rng: &mut Xoshiro256Ss, depth: usize) -> ReplayValue {
    if depth > 4 {
        return ReplayValue::Null;
    }
    match ty {
        BoundaryType::Number => {
            let n = ADVERSARIAL_IEEE_NUMBERS[rng.next_usize(ADVERSARIAL_IEEE_NUMBERS.len())];
            ReplayValue::NumberBits(n.to_bits())
        }
        BoundaryType::String => ReplayValue::String(
            ADVERSARIAL_STRINGS[rng.next_usize(ADVERSARIAL_STRINGS.len())].to_owned(),
        ),
        BoundaryType::Boolean => ReplayValue::Bool((rng.next_u64() & 1) == 1),
        BoundaryType::Null => ReplayValue::Null,
        BoundaryType::Undefined | BoundaryType::Void | BoundaryType::Symbol => {
            ReplayValue::Undefined
        }
        BoundaryType::BigInt => ReplayValue::BigInt((rng.next_u64() % 100).to_string()),
        BoundaryType::LiteralString(s) => ReplayValue::String(s.clone()),
        BoundaryType::LiteralNumber(n) => ReplayValue::NumberBits(n.to_bits()),
        BoundaryType::LiteralBool(b) => ReplayValue::Bool(*b),
        BoundaryType::Array(elem) => {
            let len = rng.next_usize(5);
            ReplayValue::Array(
                (0..len)
                    .map(|_| gen_random_boundary(elem, rng, depth + 1))
                    .collect(),
            )
        }
        BoundaryType::Tuple(elems) => ReplayValue::Array(
            elems
                .iter()
                .map(|t| gen_random_boundary(t, rng, depth + 1))
                .collect(),
        ),
        BoundaryType::Object(fields) => ReplayValue::Object(
            fields
                .iter()
                .filter_map(|f| {
                    if f.optional && (rng.next_u64() & 3) == 0 {
                        None
                    } else {
                        Some((f.name.clone(), gen_random_boundary(&f.ty, rng, depth + 1)))
                    }
                })
                .collect(),
        ),
        BoundaryType::Union(arms) => {
            let synth_arms: Vec<&BoundaryType> = arms
                .iter()
                .filter(|a| !matches!(a, BoundaryType::Symbol))
                .collect();
            if synth_arms.is_empty() {
                ReplayValue::Undefined
            } else {
                gen_random_boundary(
                    synth_arms[rng.next_usize(synth_arms.len())],
                    rng,
                    depth + 1,
                )
            }
        }
    }
}

fn satisfies_domain(domain: &ValueDomain, val: &ReplayValue) -> bool {
    match domain {
        ValueDomain::JsonSchema(schema) => {
            let Ok(jv) = replay_value_to_json(val) else {
                return false;
            };
            validate_json_schema(schema, &jv).is_ok()
        }
        ValueDomain::ContractShape(shape) => satisfies_contract(shape, val),
        ValueDomain::BoundaryType(ty) => satisfies_boundary(ty, val),
    }
}

fn satisfies_contract(shape: &ContractShape, val: &ReplayValue) -> bool {
    match (shape, val) {
        (ContractShape::Number, ReplayValue::NumberBits(_)) => true,
        (ContractShape::Bool, ReplayValue::Bool(_)) => true,
        (ContractShape::String, ReplayValue::String(_)) => true,
        (ContractShape::Unit, ReplayValue::Undefined) => true,
        (ContractShape::Option(_), ReplayValue::Null | ReplayValue::Undefined) => true,
        (ContractShape::Option(inner), v) => satisfies_contract(inner, v),
        (ContractShape::List(elem), ReplayValue::Array(items)) => {
            items.iter().all(|i| satisfies_contract(elem, i))
        }
        (ContractShape::Record(fields), ReplayValue::Object(entries)) => fields.iter().all(|(k, s)| {
            entries
                .iter()
                .find(|(ek, _)| ek == k)
                .is_some_and(|(_, v)| satisfies_contract(s, v))
        }),
        _ => false,
    }
}

fn satisfies_boundary(ty: &BoundaryType, val: &ReplayValue) -> bool {
    match (ty, val) {
        (BoundaryType::String, ReplayValue::String(_)) => true,
        (BoundaryType::Number, ReplayValue::NumberBits(_)) => true,
        (BoundaryType::Boolean, ReplayValue::Bool(_)) => true,
        (BoundaryType::Null, ReplayValue::Null) => true,
        (BoundaryType::Undefined | BoundaryType::Void, ReplayValue::Undefined) => true,
        (BoundaryType::BigInt, ReplayValue::BigInt(_)) => true,
        (BoundaryType::LiteralString(s), ReplayValue::String(v)) => s == v,
        (BoundaryType::LiteralNumber(n), ReplayValue::NumberBits(b)) => {
            f64::from_bits(*b) == *n
        }
        (BoundaryType::LiteralBool(b), ReplayValue::Bool(v)) => b == v,
        (BoundaryType::Array(elem), ReplayValue::Array(items)) => {
            items.iter().all(|i| satisfies_boundary(elem, i))
        }
        (BoundaryType::Tuple(elems), ReplayValue::Array(items)) => {
            items.len() == elems.len()
                && elems
                    .iter()
                    .zip(items.iter())
                    .all(|(t, v)| satisfies_boundary(t, v))
        }
        (BoundaryType::Object(fields), ReplayValue::Object(entries)) => fields.iter().all(|f| {
            match entries.iter().find(|(ek, _)| ek == &f.name) {
                Some((_, v)) => satisfies_boundary(&f.ty, v),
                None => f.optional,
            }
        }),
        (BoundaryType::Union(arms), v) => arms.iter().any(|a| satisfies_boundary(a, v)),
        _ => false,
    }
}

enum TrialVerdict {
    Pass,
    DiscardRequires,
    Fail(Box<Finding>),
}

fn evaluate_explore_trial(rec: &TurnRecord, cfg: &ExploreConfig) -> TrialVerdict {
    if !rec.report.ok {
        let summary = rec
            .report
            .error
            .as_ref()
            .map(TurnError::summary)
            .unwrap_or_else(|| "turn failed".into());
        if summary.contains("IBEX_REQUIRES_FAILED:") {
            return TrialVerdict::DiscardRequires;
        }
        let stack = match rec.report.error.as_ref() {
            Some(TurnError::Thrown(rep)) => rep.vm_frames.clone(),
            Some(TurnError::Stop(ctx)) => ctx.frames.clone(),
            _ => Vec::new(),
        };
        let span = stack.last().and_then(SourceSpan::from_frame);
        if summary.contains("IBEX_CONTRACT_VIOLATION:") {
            return TrialVerdict::Fail(Box::new(
                Finding::error("explore", "CONTRACT_VIOLATION", summary)
                    .with_span(span)
                    .with_stack(stack),
            ));
        }
        let is_guest_throw = matches!(rec.report.error, Some(TurnError::Thrown(_)));
        if !cfg.allow_throws || !is_guest_throw {
            let code = if is_guest_throw {
                "EXPLORE_UNCAUGHT_THROW"
            } else {
                "EXPLORE_RUNTIME_STOP"
            };
            return TrialVerdict::Fail(Box::new(
                Finding::error("explore", code, summary)
                    .with_span(span)
                    .with_stack(stack),
            ));
        }
    }
    if cfg.check_hygiene {
        let h_findings = check_quiescence(rec, &cfg.hygiene_config);
        if let Some(err) = h_findings
            .into_iter()
            .find(|f| f.severity == Severity::Error)
        {
            return TrialVerdict::Fail(Box::new(err));
        }
    }
    TrialVerdict::Pass
}

/// Explore `world`'s target entry point across adversarial corners and seeded random values drawn
/// faithfully from `domain`, shrinking the first counterexample via `ddmin` into a minimal witness.
pub fn explore_domain(
    world: &TestWorld,
    domain: &ValueDomain,
    cfg: &ExploreConfig,
) -> Result<ExploreReport, String> {
    let mut rng = Xoshiro256Ss::from_seed(cfg.seed);
    let mut candidates: Vec<ReplayValue> = generate_adversarial_corpus(domain)
        .into_iter()
        .filter(|c| satisfies_domain(domain, c))
        .collect();
    let mut attempts = 0usize;
    while candidates.len() < cfg.max_trials && attempts < cfg.max_trials.saturating_mul(4).max(16) {
        attempts += 1;
        let cand = gen_random_value(domain, &mut rng, 0);
        if satisfies_domain(domain, &cand) {
            candidates.push(cand);
        }
    }
    candidates.truncate(cfg.max_trials);
    if candidates.is_empty() && cfg.max_trials > 0 {
        return Err(
            "explore_domain could not synthesize any valid candidate matching domain (e.g. unsynthesizable Symbol or unsatisfiable bounds)"
                .into(),
        );
    }

    let mut trials_run = 0usize;
    let mut discarded_requires = 0usize;
    let mut total_fuel = 0u64;
    let mut findings = Vec::new();
    let mut minimal_counterexample: Option<ReplayValue> = None;

    let run_input = |w: &TestWorld, input: &ReplayValue| -> Result<TurnRecord, String> {
        let mut policy = FifoSchedulePolicy;
        w.run_trial_with_options(
            TrialOptions {
                args_override: Some(vec![input.clone()]),
                install_contract_prelude: true,
                ..TrialOptions::default()
            },
            &mut policy,
        )
    };

    for cand in &candidates {
        let rec = run_input(world, cand)?;
        trials_run += 1;
        total_fuel = total_fuel.saturating_add(rec.report.fuel_spent);

        match evaluate_explore_trial(&rec, cfg) {
            TrialVerdict::Pass => {}
            TrialVerdict::DiscardRequires => {
                discarded_requires += 1;
            }
            TrialVerdict::Fail(boxed_finding) => {
                let mut finding = *boxed_finding;
                // Shrink counterexample structurally within domain via `shrink_replay_value`!
                let shrunk = shrink_replay_value(cand, cfg.shrink_budget, |smaller| {
                    if !satisfies_domain(domain, smaller) {
                        return false;
                    }
                    match run_input(world, smaller) {
                        Ok(r) => matches!(evaluate_explore_trial(&r, cfg), TrialVerdict::Fail(_)),
                        Err(_) => false,
                    }
                });
                let min_rec = run_input(world, &shrunk).unwrap_or(rec);
                if let TrialVerdict::Fail(min_f) = evaluate_explore_trial(&min_rec, cfg) {
                    finding = *min_f;
                }
                let mut sc = world.scenario();
                sc.code = sc.code.with_args(vec![shrunk.clone()]);
                let witness = WitnessArtifact {
                    scenario: sc,
                    journal: min_rec.journal,
                    expect: None,
                };
                finding = finding
                    .with_witness(Some(witness))
                    .with_details(JsonValue::object([(
                        "counterexample",
                        shrunk.to_json_tagged(),
                    )]));
                minimal_counterexample = Some(shrunk);
                findings.push(finding);
                break;
            }
        }
    }

    // Optional separate `--check-boundaries` truth pass on the same inputs (never mixed with fuel!).
    if cfg.run_boundary_truth_pass && findings.is_empty() {
        let checked_world = TestWorld::new_checked(
            world.code().clone(),
            world.host_model().clone_box(),
            world.host_config().clone(),
            cfg.boundary_cast_scope,
        )?;
        for cand in &candidates {
            let rec = run_input(&checked_world, cand)?;
            if !rec.report.ok {
                let summary = rec
                    .report
                    .error
                    .as_ref()
                    .map(TurnError::summary)
                    .unwrap_or_default();
                if summary.contains("BoundaryTruthError") {
                    let stack = match rec.report.error.as_ref() {
                        Some(TurnError::Thrown(rep)) => rep.vm_frames.clone(),
                        _ => Vec::new(),
                    };
                    let span = stack.last().and_then(SourceSpan::from_frame);
                    let mut sc = checked_world.scenario();
                    sc.code = sc.code.with_args(vec![cand.clone()]);
                    findings.push(
                        Finding::error("explore", "BOUNDARY_TRUTH_VIOLATION", summary)
                            .with_span(span)
                            .with_stack(stack)
                            .with_witness(Some(WitnessArtifact {
                                scenario: sc,
                                journal: rec.journal,
                                expect: None,
                            }))
                            .with_details(JsonValue::object([(
                                "counterexample",
                                cand.to_json_tagged(),
                            )])),
                    );
                    minimal_counterexample = Some(cand.clone());
                    break;
                }
            }
        }
    }

    Ok(ExploreReport {
        trials_run,
        discarded_requires,
        total_fuel,
        minimal_counterexample,
        findings,
    })
}
