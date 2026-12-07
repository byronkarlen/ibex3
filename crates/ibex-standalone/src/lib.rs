//! Opt-in standalone single-file TypeScript CLI runtime (`ibex-stub`) and unified developer CLI (`ibex`).
//!
//! Links **0 bytes** into `ibex-vm`, `ibex-cli`, `ibex-web-core`, or `ibex-aot-rt`.
//!
//! @ref LLP 0019#3-target-architecture-prebuilt-ibc-stubs--bundler-frontend — prebuilt stub + trailer packager

#[cfg(feature = "builder")]
pub mod bundler;
pub mod host;
#[cfg(feature = "builder")]
pub mod native_resolver;
#[cfg(feature = "builder")]
pub mod stubs_fetch;
pub mod trailer;
pub mod vfs;

/// Re-export `host` as `cli_host` for ergonomic imports.
pub use host as cli_host;

/// Node built-in specifiers supported by the Tier 1 CLI host (`ibex-stub`).
pub const SUPPORTED_NODE_BUILTINS: &[&str] = &[
    "node:assert",
    "node:assert/strict",
    "node:buffer",
    "node:child_process",
    "node:console",
    "node:crypto",
    "node:events",
    "node:fs",
    "node:fs/promises",
    "node:module",
    "node:os",
    "node:path",
    "node:path/posix",
    "node:perf_hooks",
    "node:process",
    "node:querystring",
    "node:readline",
    "node:readline/promises",
    "node:sqlite",
    "node:stream",
    "node:stream/promises",
    "node:stream/web",
    "node:string_decoder",
    "node:timers",
    "node:timers/promises",
    "node:tty",
    "node:url",
    "node:util",
    "node:zlib",
];

/// Normalize a Node built-in specifier (`"fs"` -> `"node:fs"`), returning `None` if it is not
/// a known bare Node specifier or `node:`-prefixed specifier.
pub fn normalize_node_specifier(spec: &str) -> Option<String> {
    if let Some(rest) = spec.strip_prefix("node:") {
        return Some(format!("node:{rest}"));
    }
    let candidate = format!("node:{spec}");
    if SUPPORTED_NODE_BUILTINS.contains(&candidate.as_str()) {
        return Some(candidate);
    }
    None
}
