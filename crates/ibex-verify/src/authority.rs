//! Static `.ibc` `CapManifest` diff and runtime `EffectClass`/`taint_mask` authority diff
//! (`LLP 0018.003 §2.2`).
//!
//! Honestly reflects `ibex3`'s two capability paths:
//! 1. Static `.ibc` trailing `CapManifest` (`ibex_bc::ModuleView::cap_manifest`) for
//!    `compile_with_resolver` / `exact:*` bundles and `required_profiles`.
//! 2. Runtime `(tool, EffectClass)` call multisets and `taint_mask`s across `ToolRegistry` and
//!    `exact:*` `CapCallback` execution transcripts.
//!
//! @ref LLP 0018.003#22-static--runtime-authority-diff-cratesibex-verifysrcauthorityrs — AuthorityDiffer

use crate::report::Finding;
use crate::world::TurnRecord;
use crate::verify_rt::{EffectClass, JsonValue};
use ibex_bc::{format_profile_bits, verify_module_header};
use std::collections::{BTreeMap, BTreeSet};

/// Policy governing whether capability/profile/effect escalations fail verification.
#[derive(Clone, Debug)]
pub struct AuthorityDiffPolicy {
    pub forbid_escalation: bool,
}

impl Default for AuthorityDiffPolicy {
    fn default() -> Self {
        Self {
            forbid_escalation: true,
        }
    }
}

/// Static `.ibc` `CapManifest` difference between `old.ibc` and `new.ibc`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct StaticManifestDiff {
    pub old_profiles: u32,
    pub new_profiles: u32,
    pub added_profiles: u32,
    pub removed_profiles: u32,
    pub added_capabilities: Vec<(String, String)>,
    pub removed_capabilities: Vec<(String, String)>,
}

/// Runtime capability call multiset & taint-mask difference between `old` and `new` runs.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct RuntimeAuthorityDiff {
    pub added_tools: Vec<(String, EffectClass, usize)>,
    pub increased_effects: Vec<(String, EffectClass, usize, usize)>,
    pub old_taint_mask: u64,
    pub new_taint_mask: u64,
    pub added_taint_bits: u64,
}

/// Combined authority diff report.
#[derive(Clone, Debug, Default)]
pub struct AuthorityDiffReport {
    pub static_diff: Option<StaticManifestDiff>,
    pub runtime_diff: Option<RuntimeAuthorityDiff>,
    pub findings: Vec<Finding>,
}

/// Decode trailing `.ibc` `CapManifest`s on `old_ibc` and `new_ibc` and diff `required_profiles`
/// plus `(package_id, cap_spec)` grants (`LLP 0018.003 §2.2`).
pub fn diff_static_cap_manifests(
    old_ibc: &[u8],
    new_ibc: &[u8],
    policy: &AuthorityDiffPolicy,
) -> Result<AuthorityDiffReport, String> {
    let old_view = verify_module_header(old_ibc).map_err(|e| format!("invalid old .ibc: {e}"))?;
    let new_view = verify_module_header(new_ibc).map_err(|e| format!("invalid new .ibc: {e}"))?;
    let old_m = old_view.cap_manifest();
    let new_m = new_view.cap_manifest();

    let old_profiles = old_m.as_ref().map(|m| m.required_profiles).unwrap_or(0);
    let new_profiles = new_m.as_ref().map(|m| m.required_profiles).unwrap_or(0);
    let added_profiles = new_profiles & !old_profiles;
    let removed_profiles = old_profiles & !new_profiles;

    let old_caps: BTreeSet<(String, String)> = old_m
        .map(|m| m.capabilities.into_iter().collect())
        .unwrap_or_default();
    let new_caps: BTreeSet<(String, String)> = new_m
        .map(|m| m.capabilities.into_iter().collect())
        .unwrap_or_default();

    let added_capabilities: Vec<(String, String)> =
        new_caps.difference(&old_caps).cloned().collect();
    let removed_capabilities: Vec<(String, String)> =
        old_caps.difference(&new_caps).cloned().collect();

    let mut findings = Vec::new();
    if policy.forbid_escalation && (added_profiles != 0 || !added_capabilities.is_empty()) {
        let caps_str: Vec<String> = added_capabilities
            .iter()
            .map(|(pkg, cap)| format!("{pkg}:{cap}"))
            .collect();
        findings.push(
            Finding::error(
                "authority",
                "AUTHORITY_MANIFEST_ESCALATION",
                format!(
                    "static .ibc CapManifest escalated: added_profiles=[{}], added_capabilities=[{}]",
                    format_profile_bits(added_profiles),
                    caps_str.join(", ")
                ),
            )
            .with_details(JsonValue::object([
                (
                    "addedProfiles",
                    JsonValue::String(format_profile_bits(added_profiles)),
                ),
                (
                    "addedCapabilities",
                    JsonValue::Array(caps_str.into_iter().map(JsonValue::String).collect()),
                ),
            ])),
        );
    }

    Ok(AuthorityDiffReport {
        static_diff: Some(StaticManifestDiff {
            old_profiles,
            new_profiles,
            added_profiles,
            removed_profiles,
            added_capabilities,
            removed_capabilities,
        }),
        runtime_diff: None,
        findings,
    })
}

/// Diff runtime `(tool, EffectClass)` call multisets and unioned `taint_mask`s across two sets of
/// [`TurnRecord`]s (`LLP 0018.003 §2.2`).
pub fn diff_runtime_authority(
    old_records: &[TurnRecord],
    new_records: &[TurnRecord],
    policy: &AuthorityDiffPolicy,
) -> AuthorityDiffReport {
    let mut old_counts: BTreeMap<(String, &'static str), (EffectClass, usize)> = BTreeMap::new();
    let mut new_counts: BTreeMap<(String, &'static str), (EffectClass, usize)> = BTreeMap::new();
    let mut old_taint = 0u64;
    let mut new_taint = 0u64;

    for r in old_records {
        old_taint |= r.report.taint_mask;
        for c in &r.report.tool_calls {
            let entry = old_counts
                .entry((c.tool.clone(), c.effect.as_str()))
                .or_insert((c.effect, 0));
            entry.1 += 1;
        }
    }
    for r in new_records {
        new_taint |= r.report.taint_mask;
        for c in &r.report.tool_calls {
            let entry = new_counts
                .entry((c.tool.clone(), c.effect.as_str()))
                .or_insert((c.effect, 0));
            entry.1 += 1;
        }
    }

    let mut added_tools = Vec::new();
    let mut increased_effects = Vec::new();
    let mut findings = Vec::new();

    for ((tool, eff_key), &(effect, new_n)) in &new_counts {
        let old_n = old_counts
            .get(&(tool.clone(), *eff_key))
            .map(|&(_, n)| n)
            .unwrap_or(0);
        if old_n == 0 {
            added_tools.push((tool.clone(), effect, new_n));
            if policy.forbid_escalation
                && matches!(effect, EffectClass::Idempotent | EffectClass::Effect)
            {
                findings.push(
                    Finding::error(
                        "authority",
                        "AUTHORITY_EFFECT_ESCALATION",
                        format!(
                            "new code invoked mutating tool '{tool}' (effect={}, count={new_n}) never called by old code",
                            effect.as_str()
                        ),
                    )
                    .with_details(JsonValue::object([
                        ("tool", JsonValue::String(tool.clone())),
                        ("effect", JsonValue::String(effect.as_str().into())),
                        ("oldCount", JsonValue::Number(0.0)),
                        ("newCount", JsonValue::Number(new_n as f64)),
                    ])),
                );
            }
        } else if new_n > old_n && matches!(effect, EffectClass::Idempotent | EffectClass::Effect) {
            increased_effects.push((tool.clone(), effect, old_n, new_n));
            if policy.forbid_escalation {
                findings.push(
                    Finding::error(
                        "authority",
                        "AUTHORITY_EFFECT_ESCALATION",
                        format!(
                            "new code increased mutating tool '{tool}' (effect={}) calls from {old_n} to {new_n}",
                            effect.as_str()
                        ),
                    )
                    .with_details(JsonValue::object([
                        ("tool", JsonValue::String(tool.clone())),
                        ("effect", JsonValue::String(effect.as_str().into())),
                        ("oldCount", JsonValue::Number(old_n as f64)),
                        ("newCount", JsonValue::Number(new_n as f64)),
                    ])),
                );
            }
        }
    }

    let added_taint_bits = new_taint & !old_taint;
    if policy.forbid_escalation && added_taint_bits != 0 {
        findings.push(
            Finding::error(
                "authority",
                "AUTHORITY_TAINT_ESCALATION",
                format!(
                    "new code acquired additional taint bitmask 0x{added_taint_bits:x} (old=0x{old_taint:x}, new=0x{new_taint:x})"
                ),
            )
            .with_details(JsonValue::object([
                ("oldTaintMask", JsonValue::Number(old_taint as f64)),
                ("newTaintMask", JsonValue::Number(new_taint as f64)),
                ("addedTaintBits", JsonValue::Number(added_taint_bits as f64)),
            ])),
        );
    }

    AuthorityDiffReport {
        static_diff: None,
        runtime_diff: Some(RuntimeAuthorityDiff {
            added_tools,
            increased_effects,
            old_taint_mask: old_taint,
            new_taint_mask: new_taint,
            added_taint_bits,
        }),
        findings,
    }
}
