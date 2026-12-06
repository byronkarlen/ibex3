//! Single-source pure `PackagePolicy` (`T5(2)`) supply-chain confinement & default-deny
//! decision logic shared directly between production `ibex-compile`
//! (`crates/ibex-compile/src/cap_manifest.rs`) and the Verus proof suite
//! (`formal/verus/package_policy_proofs.rs`).
//!
//! Zero runtime dependencies: under normal `rustc` builds `cfg(verus_keep_ghost)` is unset
//! and every `verus_spec` evaporates into pure `#[inline(always)]` Rust. Under `verus`,
//! the exact same compiled function bodies are verified directly with zero mirror copies
//! and zero `assume`/`external_body`.
//!
//! @ref LLP 0015#6-phased-execution-plan — single-source PackagePolicy core
//! @ref LLP 0013#5-concrete-ibex3-gaps-closed-under-this-rfc — relative-path package confinement

#![allow(unexpected_cfgs)]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn is_relative_bytes_spec(spec: Seq<u8>) -> bool {
    (spec.len() == 1 && spec[0] == b'.')
    || (spec.len() == 2 && spec[0] == b'.' && spec[1] == b'.')
    || (spec.len() >= 2 && spec[0] == b'.' && (spec[1] == b'/' || spec[1] == b'\\'))
    || (spec.len() >= 3 && spec[0] == b'.' && spec[1] == b'.' && (spec[2] == b'/' || spec[2] == b'\\'))
}

} // verus!

/// Return `true` when raw UTF-8 specifier bytes represent a relative module path
/// (`"."`, `".."`, `"./*"`, `"../*"`, `".\\*"`, `"..\\*"`).
#[cfg_attr(verus_keep_ghost, verus_spec(rel =>
    ensures rel == is_relative_bytes_spec(spec@)
))]
#[inline(always)]
pub const fn is_relative_specifier_bytes(spec: &[u8]) -> bool {
    let n = spec.len();
    if n == 1 && spec[0] == b'.' {
        return true;
    }
    if n == 2 && spec[0] == b'.' && spec[1] == b'.' {
        return true;
    }
    if n >= 2 && spec[0] == b'.' && (spec[1] == b'/' || spec[1] == b'\\') {
        return true;
    }
    if n >= 3 && spec[0] == b'.' && spec[1] == b'.' && (spec[2] == b'/' || spec[2] == b'\\') {
        return true;
    }
    false
}

/// Fail closed when a relative specifier escapes `importer_pkg` into a distinct `target_pkg`.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures
        ok == !(is_relative_bytes_spec(raw_specifier@) && !same_package),
        (is_relative_bytes_spec(raw_specifier@) && !same_package) ==> !ok,
        same_package ==> ok,
))]
#[inline(always)]
pub const fn check_relative_confinement_decision(
    same_package: bool,
    raw_specifier: &[u8],
) -> bool {
    !(is_relative_specifier_bytes(raw_specifier) && !same_package)
}

/// Core import-edge allow/deny decision:
/// - Same-package imports are always permitted.
/// - When `importer_pkg` has an explicit policy entry, `target_pkg` must be listed.
/// - Otherwise permits iff `!default_deny_imports`.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires
        target_allowed ==> has_importer_entry,
    ensures
        same_package ==> ok,
        (!same_package && default_deny_imports && ok) ==> target_allowed,
        (!same_package && has_importer_entry) ==> (ok == target_allowed),
        (!same_package && !has_importer_entry) ==> (ok == !default_deny_imports),
))]
#[inline(always)]
pub const fn check_import_edge_decision(
    same_package: bool,
    has_importer_entry: bool,
    target_allowed: bool,
    default_deny_imports: bool,
) -> bool {
    if same_package {
        return true;
    }
    if has_importer_entry {
        target_allowed
    } else {
        !default_deny_imports
    }
}

/// Core virtual capability grant allow/deny decision:
/// - When `package_id` has an explicit policy entry, `cap_spec` must be listed.
/// - Otherwise permits iff `!default_deny_capabilities`.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires
        cap_allowed ==> has_package_entry,
    ensures
        (default_deny_capabilities && ok) ==> cap_allowed,
        cap_allowed ==> ok,
        has_package_entry ==> (ok == cap_allowed),
        !has_package_entry ==> (ok == !default_deny_capabilities),
))]
#[inline(always)]
pub const fn check_capability_decision(
    has_package_entry: bool,
    cap_allowed: bool,
    default_deny_capabilities: bool,
) -> bool {
    if has_package_entry {
        cap_allowed
    } else {
        !default_deny_capabilities
    }
}
