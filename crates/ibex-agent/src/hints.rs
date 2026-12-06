//! Actionable absent-global repair hints, Levenshtein did-you-mean suggestions, and compact
//! ~300-token environment cards for coding agents (`LLP 0016.003 §2.4`).
//!
//! Strictly cold path: runs only on error formatting or explicit `describe` calls, never on the
//! VM dispatch loop, and filters every tool suggestion strictly to the caller's visible grants.
//!
//! @ref LLP 0016.003#24-absent-global-repair-hints-runtime-did-you-mean--environment-card-cratesibex-agentsrchintsrs — repair hints & environment card

use crate::tools::ToolMeta;
use crate::web_core::WebCoreProfile;
use std::collections::BTreeSet;

/// Compute bounded Levenshtein edit distance (ASCII/Unicode char-level) for short identifier names.
pub fn levenshtein(a: &str, b: &str) -> usize {
    let a_chars: Vec<char> = a.chars().collect();
    let b_chars: Vec<char> = b.chars().collect();
    let m = a_chars.len();
    let n = b_chars.len();
    if m == 0 {
        return n;
    }
    if n == 0 {
        return m;
    }
    let mut prev: Vec<usize> = (0..=n).collect();
    let mut curr = vec![0usize; n + 1];
    for i in 1..=m {
        curr[0] = i;
        for j in 1..=n {
            let cost = usize::from(a_chars[i - 1] != b_chars[j - 1]);
            curr[j] = (prev[j] + 1)
                .min(curr[j - 1] + 1)
                .min(prev[j - 1] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[n]
}

/// Find the closest visible tool name within Levenshtein edit distance `<= max_dist`.
pub fn closest_tool_name<'a>(
    query: &str,
    metas: &'a [ToolMeta],
    visible_filter: Option<&BTreeSet<String>>,
    max_dist: usize,
) -> Option<&'a str> {
    if query.len() > 256 {
        return None;
    }
    let q_lower = query.to_ascii_lowercase();
    let q_len = q_lower.chars().count();
    let mut best: Option<(usize, &'a str)> = None;
    for m in metas {
        if let Some(allowed) = visible_filter
            && !allowed.contains(&m.name)
        {
            continue;
        }
        if m.name.len() > 256 || m.name.chars().count().abs_diff(q_len) > max_dist {
            continue;
        }
        let d = levenshtein(&q_lower, &m.name.to_ascii_lowercase());
        if d > 0 && d <= max_dist {
            match best {
                Some((bd, bn)) if (d, m.name.as_str()) >= (bd, bn) => {}
                _ => best = Some((d, m.name.as_str())),
            }
        }
    }
    best.map(|(_, name)| name)
}

/// Return an actionable repair hint for an absent Node/browser global identifier (e.g., `fetch`,
/// `require`, `fs`, `process`, `Buffer`, or disabled Web Core globals).
pub fn absent_global_hint(
    ident: &str,
    metas: &[ToolMeta],
    visible_filter: Option<&BTreeSet<String>>,
    web_core: &WebCoreProfile,
) -> Option<String> {
    let find_matching_tool = |keywords: &[&str]| -> Option<String> {
        for m in metas {
            if let Some(allowed) = visible_filter
                && !allowed.contains(&m.name)
            {
                continue;
            }
            let lower = m.name.to_ascii_lowercase();
            if keywords.iter().any(|k| lower.contains(k)) {
                return Some(m.name.clone());
            }
        }
        None
    };

    match ident {
        "fetch" => {
            if let Some(http_tool) = find_matching_tool(&["http", "fetch", "request", "web"]) {
                Some(format!(
                    "`fetch` is not a global in ibex3; use `tools.{http_tool}(...)` instead"
                ))
            } else {
                Some(
                    "`fetch` is not a global in ibex3; use an HTTP tool on `globalThis.tools` (call `tools.$describe()`)"
                        .into(),
                )
            }
        }
        "require" | "module" | "exports" | "__dirname" | "__filename" => Some(
            "CommonJS (`require`/`module`) is not supported in ibex3; use static ESM `import ... from \"./file.ts\"` for workspace modules or `globalThis.tools`"
                .into(),
        ),
        "fs" | "process" | "child_process" | "os" | "path" => {
            if let Some(fs_tool) = find_matching_tool(&["fs", "file", "read", "write"]) {
                Some(format!(
                    "Node built-in `{ident}` is disabled in the sandbox; use `tools.{fs_tool}(...)` or `globalThis.artifacts`"
                ))
            } else {
                Some(format!(
                    "Node built-in `{ident}` is disabled in the sandbox; use `globalThis.tools` or `globalThis.artifacts`"
                ))
            }
        }
        "Buffer" => {
            if web_core.any_enabled() {
                Some(
                    "Node `Buffer` is not available; use `Uint8Array`, `TextEncoder`/`TextDecoder`, or `atob`/`btoa`"
                        .into(),
                )
            } else {
                Some("Node `Buffer` is not available; use `Uint8Array` / `DataView`".into())
            }
        }
        "URL" | "URLSearchParams" | "TextEncoder" | "TextDecoder" | "atob" | "btoa"
        | "AbortController" | "AbortSignal" | "EventTarget" | "DOMException"
            if !web_core.any_enabled() =>
        {
            Some(format!(
                "`{ident}` requires Web Core (`web_core.tier1` / `--web-core`), which is disabled on this sandbox"
            ))
        }
        "crypto" if !web_core.subtle_crypto => Some(
            "`crypto` requires Web Core `subtle_crypto` (`--web-core=crypto`), which is disabled on this sandbox"
                .into(),
        ),
        "CompressionStream" | "DecompressionStream" | "Blob" | "Headers" | "ReadableStream"
            if !web_core.compression =>
        {
            Some(format!(
                "`{ident}` requires Web Core `compression` (`--web-core=compression`), which is disabled on this sandbox"
            ))
        }
        _ => None,
    }
}

/// Derive a cold-path repair hint from a runtime JS exception summary/message.
pub fn runtime_error_hint(
    error_summary: &str,
    metas: &[ToolMeta],
    visible_filter: Option<&BTreeSet<String>>,
    web_core: &WebCoreProfile,
) -> Option<String> {
    // 1. ReferenceError: <ident> is not defined
    if let Some(rest) = error_summary
        .split("ReferenceError:")
        .nth(1)
        .map(str::trim)
        && let Some(ident) = rest.strip_suffix("is not defined").map(str::trim)
        && let Some(hint) = absent_global_hint(ident, metas, visible_filter, web_core)
    {
        return Some(hint);
    }

    // 2. TypeError calling missing property on tools (e.g. `tools.readFil is not a function`
    //    or `Cannot read properties of undefined` / `<name> is not a function`)
    if error_summary.contains("TypeError:") && error_summary.contains("is not a function") {
        // Check patterns like `tools.foo is not a function` or `foo is not a function`
        if let Some(after) = error_summary.split("TypeError:").nth(1) {
            let lhs = after
                .split("is not a function")
                .next()
                .unwrap_or("")
                .trim()
                .trim_matches('\'')
                .trim_matches('"');
            let candidate = lhs.strip_prefix("tools.").unwrap_or(lhs);
            if !candidate.is_empty()
                && let Some(suggestion) = closest_tool_name(candidate, metas, visible_filter, 2)
            {
                return Some(format!(
                    "unknown tool 'tools.{candidate}'; did you mean 'tools.{suggestion}'?"
                ));
            }
        }
    }

    // 3. `tools.<name>: argument schema violation` -> hint to inspect signature
    if error_summary.contains("argument schema violation") {
        return Some(
            "check the required argument shape via `tools.$describe(\"<prefix>\")`".into(),
        );
    }

    None
}

/// Build a compact (~250–350 tokens, `<= 1,600` bytes) environment card describing the active
/// ibex3 agent sandbox cleanly for LLM system prompts.
#[allow(clippy::too_many_arguments)]
pub fn build_environment_card(
    is_typescript: bool,
    stateful_session: bool,
    web_core: &WebCoreProfile,
    max_heap_bytes: usize,
    fuel_budget: u64,
    metas: &[ToolMeta],
    visible_filter: Option<&BTreeSet<String>>,
    workspace_paths: &[String],
    has_preludes: bool,
) -> String {
    let lang = if is_typescript {
        "ES2024 + TypeScript (type-stripped)"
    } else {
        "ES2024 JavaScript"
    };
    let web_labels = web_core.labels();
    let web_str = if web_labels.is_empty() {
        "none (core ES2024 + structuredClone + timers only)".to_owned()
    } else {
        web_labels.join(", ")
    };

    let mut visible_count = 0usize;
    let mut namespaces = BTreeSet::new();
    for m in metas {
        if let Some(allowed) = visible_filter
            && !allowed.contains(&m.name)
        {
            continue;
        }
        visible_count += 1;
        if let Some((ns, _)) = m.name.split_once('.') {
            namespaces.insert(ns.to_owned());
        } else {
            namespaces.insert(m.name.clone());
        }
    }
    let ns_preview: Vec<String> = namespaces.iter().take(12).cloned().collect();
    let ns_str = if ns_preview.is_empty() {
        "none".to_owned()
    } else if namespaces.len() > 12 {
        format!("{}, ... (+{})", ns_preview.join(", "), namespaces.len() - 12)
    } else {
        ns_preview.join(", ")
    };

    let session_str = if stateful_session {
        "Stateful session: top-level `const`/`let`/`function`/`class` bindings persist across turns (redeclaring `const` creates a fresh binding); trailing expression auto-returns; top-level `await` & `return` supported."
    } else {
        "Stateless turn: fresh realm each run; trailing expression auto-returns; top-level `await` & `return` supported."
    };

    let ws_str = if workspace_paths.is_empty() {
        "none".to_owned()
    } else {
        let preview: Vec<&str> = workspace_paths.iter().take(6).map(String::as_str).collect();
        if workspace_paths.len() > 6 {
            format!("{} (+{} more)", preview.join(", "), workspace_paths.len() - 6)
        } else {
            preview.join(", ")
        }
    };

    let mut card = format!(
        "ibex3 Agent Sandbox\n\
         - Language: {lang}\n\
         - Execution: {session_str}\n\
         - Web Core: {web_str}\n\
         - Unavailable globals: fetch, require, fs, process, Buffer (use globalThis.tools / globalThis.artifacts)\n\
         - Tools ({visible_count}): {ns_str} (call `tools.$describe(prefix?)` for signatures)\n\
         - Artifacts: `artifacts.{{isArtifact,meta,slice,text,lines,grep,fromBytes,fromText}}`\n\
         - Workspace modules: {ws_str}\n\
         - Preludes: {}\n\
         - Budgets: maxHeap={} MiB, turnFuel={fuel_budget}",
        if has_preludes {
            "globalThis.prelude (frozen)"
        } else {
            "none"
        },
        max_heap_bytes / (1024 * 1024),
    );
    if card.len() > 1580 {
        let mut cut = 1560.min(card.len());
        while cut > 0 && !card.is_char_boundary(cut) {
            cut -= 1;
        }
        card.truncate(cut);
        card.push_str("\n...(truncated)");
    }
    card
}
