//! Embedded canonical pure-`.ibx.ts` standard library (`@ibex/std/*`, `LLP 0020.010 §5`).
//!
//! Resolved directly by `module_link.rs` with zero filesystem or network I/O.

pub(crate) const STD_RESULT: &str = include_str!("../../../std/ibex-ts/result.ibx.ts");
pub(crate) const STD_ALGO: &str = include_str!("../../../std/ibex-ts/algo.ibx.ts");
pub(crate) const STD_BITSET: &str = include_str!("../../../std/ibex-ts/bitset.ibx.ts");
pub(crate) const STD_TEXT: &str = include_str!("../../../std/ibex-ts/text.ibx.ts");
pub(crate) const STD_HASH: &str = include_str!("../../../std/ibex-ts/hash.ibx.ts");
pub(crate) const STD_JSON: &str = include_str!("../../../std/ibex-ts/json.ibx.ts");
pub(crate) const STD_POOL: &str = include_str!("../../../std/ibex-ts/pool.ibx.ts");
pub(crate) const STD_MAP: &str = include_str!("../../../std/ibex-ts/map.ibx.ts");
pub(crate) const STD_CRYPTO: &str = include_str!("../../../std/ibex-ts/crypto.ibx.ts");
pub(crate) const STD_DFA: &str = include_str!("../../../std/ibex-ts/dfa.ibx.ts");

pub(crate) const ALL_STD_MODULES: &[(&str, &str)] = &[
    ("@ibex/std/result", STD_RESULT),
    ("@ibex/std/algo", STD_ALGO),
    ("@ibex/std/bitset", STD_BITSET),
    ("@ibex/std/text", STD_TEXT),
    ("@ibex/std/hash", STD_HASH),
    ("@ibex/std/json", STD_JSON),
    ("@ibex/std/pool", STD_POOL),
    ("@ibex/std/map", STD_MAP),
    ("@ibex/std/crypto", STD_CRYPTO),
    ("@ibex/std/dfa", STD_DFA),
];

/// Map an `@ibex/std/<name>` import specifier to its canonical static key.
pub(crate) fn resolve_std_key(spec: &str) -> Option<&'static str> {
    match spec {
        "@ibex/std/result" => Some("@ibex/std/result"),
        "@ibex/std/algo" => Some("@ibex/std/algo"),
        "@ibex/std/bitset" => Some("@ibex/std/bitset"),
        "@ibex/std/text" => Some("@ibex/std/text"),
        "@ibex/std/hash" => Some("@ibex/std/hash"),
        "@ibex/std/json" => Some("@ibex/std/json"),
        "@ibex/std/pool" => Some("@ibex/std/pool"),
        "@ibex/std/map" => Some("@ibex/std/map"),
        "@ibex/std/crypto" => Some("@ibex/std/crypto"),
        "@ibex/std/dfa" => Some("@ibex/std/dfa"),
        _ => None,
    }
}

/// Return the embedded canonical `.ibx.ts` source for a canonical `@ibex/std/*` key.
pub(crate) fn resolve_embedded_std_source(spec: &str) -> Option<&'static str> {
    match spec {
        "@ibex/std/result" => Some(STD_RESULT),
        "@ibex/std/algo" => Some(STD_ALGO),
        "@ibex/std/bitset" => Some(STD_BITSET),
        "@ibex/std/text" => Some(STD_TEXT),
        "@ibex/std/hash" => Some(STD_HASH),
        "@ibex/std/json" => Some(STD_JSON),
        "@ibex/std/pool" => Some(STD_POOL),
        "@ibex/std/map" => Some(STD_MAP),
        "@ibex/std/crypto" => Some(STD_CRYPTO),
        "@ibex/std/dfa" => Some(STD_DFA),
        _ => None,
    }
}
