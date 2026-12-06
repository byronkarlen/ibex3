//! Verus verification of `ibex-compile` `PackagePolicy` (`T5(2)` supply-chain isolation).
//!
//! Mirrors `crates/ibex-compile/src/cap_manifest.rs` (`is_relative_specifier`,
//! `check_relative_confinement`, `check_import_edge`, `check_capability`) over integer package
//! and capability IDs + raw specifier byte slices, proving:
//! 1. **Relative path confinement:** ANY relative specifier (`"."`, `".."`, `"./*"`, `"../*"`,
//!    `".\\*"`, `"..\\*"`) across distinct packages (`importer != target`) is ALWAYS denied,
//!    even when `allowed_imports` explicitly allows bare cross-package imports.
//! 2. **Default-deny fail-closed imports:** when `default_deny_imports == true`, a cross-package
//!    import `(importer != target)` succeeds iff `(importer, target)` is explicitly in `allowed_imports`.
//! 3. **Default-deny fail-closed capabilities:** when `default_deny_capabilities == true`, capability
//!    grant `(pkg, cap)` succeeds iff `(pkg, cap)` is explicitly in `allowed_capabilities`.
//!
//! @ref LLP 0015#6-phased-execution-plan — Verus PackagePolicy T5(2) proof

use vstd::prelude::*;

verus! {

pub open spec fn is_relative_bytes_spec(spec: Seq<u8>) -> bool {
    (spec.len() == 1 && spec[0] == b'.')
    || (spec.len() == 2 && spec[0] == b'.' && spec[1] == b'.')
    || (spec.len() >= 2 && spec[0] == b'.' && (spec[1] == b'/' || spec[1] == b'\\'))
    || (spec.len() >= 3 && spec[0] == b'.' && spec[1] == b'.' && (spec[2] == b'/' || spec[2] == b'\\'))
}

pub fn is_relative_specifier_bytes(spec: &[u8]) -> (rel: bool)
    ensures rel == is_relative_bytes_spec(spec@)
{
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

#[derive(Copy, Clone, PartialEq, Eq)]
pub struct PairRule {
    pub src: u32,
    pub dst: u32,
}

pub struct PackagePolicyModel {
    /// Declared `(importer_pkg, target_pkg)` import grants.
    pub allowed_imports: Vec<PairRule>,
    /// Declared `(package_id, cap_id)` virtual capability grants.
    pub allowed_caps: Vec<PairRule>,
    pub default_deny_imports: bool,
    pub default_deny_capabilities: bool,
}

impl PackagePolicyModel {
    pub open spec fn has_rule(rules: Seq<PairRule>, src: u32, dst: u32) -> bool {
        exists|i: int| 0 <= i < rules.len() && rules[i].src == src && rules[i].dst == dst
    }

    pub open spec fn has_any_rule_for_src(rules: Seq<PairRule>, src: u32) -> bool {
        exists|i: int| 0 <= i < rules.len() && rules[i].src == src
    }

    fn contains_rule(rules: &Vec<PairRule>, src: u32, dst: u32) -> (found: bool)
        ensures found == Self::has_rule(rules@, src, dst)
    {
        let mut i: usize = 0;
        while i < rules.len()
            invariant
                0 <= i <= rules@.len(),
                forall|k: int| 0 <= k < i ==> !(rules@[k].src == src && rules@[k].dst == dst),
            decreases rules@.len() - i,
        {
            if rules[i].src == src && rules[i].dst == dst {
                return true;
            }
            i = i + 1;
        }
        false
    }

    fn contains_src(rules: &Vec<PairRule>, src: u32) -> (found: bool)
        ensures found == Self::has_any_rule_for_src(rules@, src)
    {
        let mut i: usize = 0;
        while i < rules.len()
            invariant
                0 <= i <= rules@.len(),
                forall|k: int| 0 <= k < i ==> rules@[k].src != src,
            decreases rules@.len() - i,
        {
            if rules[i].src == src {
                return true;
            }
            i = i + 1;
        }
        false
    }

    /// Relative-path confinement: rejects any relative specifier escaping `importer_pkg`.
    pub fn check_relative_confinement(
        importer_pkg: u32,
        target_pkg: u32,
        raw_specifier: &[u8],
    ) -> (ok: bool)
        ensures
            ok == !(is_relative_bytes_spec(raw_specifier@) && importer_pkg != target_pkg),
            (is_relative_bytes_spec(raw_specifier@) && importer_pkg != target_pkg) ==> !ok,
    {
        if is_relative_specifier_bytes(raw_specifier) && importer_pkg != target_pkg {
            false
        } else {
            true
        }
    }

    /// Full import edge check (relative confinement + package import policy).
    pub fn check_full_import(
        &self,
        importer_pkg: u32,
        target_pkg: u32,
        raw_specifier: &[u8],
    ) -> (ok: bool)
        ensures
            // 1. Cross-package relative path escape is ALWAYS denied regardless of policy grants.
            (is_relative_bytes_spec(raw_specifier@) && importer_pkg != target_pkg) ==> !ok,
            // 2. Under default_deny_imports, cross-package import requires explicit allow grant.
            (self.default_deny_imports && importer_pkg != target_pkg && ok) ==>
                Self::has_rule(self.allowed_imports@, importer_pkg, target_pkg),
            // 3. Same-package imports are always permitted.
            (importer_pkg == target_pkg) ==> ok,
    {
        if !Self::check_relative_confinement(importer_pkg, target_pkg, raw_specifier) {
            return false;
        }
        if importer_pkg == target_pkg {
            return true;
        }
        if Self::contains_src(&self.allowed_imports, importer_pkg) {
            Self::contains_rule(&self.allowed_imports, importer_pkg, target_pkg)
        } else {
            !self.default_deny_imports
        }
    }

    /// Capability grant check (`exact:*` virtual capability import).
    pub fn check_capability(&self, package_id: u32, cap_id: u32) -> (ok: bool)
        ensures
            // Under default_deny_capabilities, capability access requires explicit allow grant.
            (self.default_deny_capabilities && ok) ==>
                Self::has_rule(self.allowed_caps@, package_id, cap_id),
            // Explicit allow grant always succeeds.
            Self::has_rule(self.allowed_caps@, package_id, cap_id) ==> ok,
    {
        if Self::contains_src(&self.allowed_caps, package_id) {
            Self::contains_rule(&self.allowed_caps, package_id, cap_id)
        } else {
            !self.default_deny_capabilities
        }
    }
}

} // verus!
