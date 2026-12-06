#![no_main]

use std::time::Duration;

use ibex_agent::artifact_json::{
    JsonOutlineOptions, JsonSelectOptions, json_outline_bytes, json_select_bytes,
    parse_json_pointer,
};
use ibex_agent::replay_exec::replay_bundle_offline_with_limits;
use ibex_agent::{
    AgentSandbox, AgentSandboxConfig, Checkpoint, JsonValue, ReplayBundle, ReplayLimits,
    ToolRegistry, validate_json_schema,
};
use libfuzzer_sys::fuzz_target;

fn fuzz_cfg() -> AgentSandboxConfig {
    AgentSandboxConfig {
        max_heap_bytes: 4 * 1024 * 1024,
        fuel_budget: 15_000,
        timeout: Some(Duration::from_millis(250)),
        hardened_va_cage: false,
        ..AgentSandboxConfig::default()
    }
}

thread_local! {
    static SANDBOX: Option<AgentSandbox> = AgentSandbox::new(ToolRegistry::new(), fuzz_cfg()).ok();
}

fuzz_target!(|data: &[u8]| {
    if data.is_empty() || data.len() > 64 * 1024 {
        return;
    }

    let cfg = fuzz_cfg();
    let reg = ToolRegistry::new();

    // 1. Binary IBXC v2 checkpoint envelope + embedded IBS0 snapshot decoder.
    let _ = Checkpoint::from_ibs0_bytes(data, &reg, &cfg);

    // 2. Zero-DOM streaming JSON outliner & RFC 6901 pointer selector.
    let _ = json_outline_bytes(data, &JsonOutlineOptions::default(), |_| Ok(()));
    let _ = json_select_bytes(data, "/items", &JsonSelectOptions::default(), |_| Ok(()));

    if let Ok(s) = std::str::from_utf8(data) {
        // 3. RFC 6901 pointer parser & JSON DOM + schema validation.
        let _ = parse_json_pointer(s);
        if let Ok(val) = JsonValue::parse_with_max_bytes(s, 64 * 1024) {
            let _ = validate_json_schema(&val, &val);
        }

        // 4. Causal v2 ReplayBundle JSON decoder + offline playback under tight limits.
        if let Ok(bundle) = ReplayBundle::from_json_str(s) {
            let limits = ReplayLimits {
                max_heap_bytes: 4 * 1024 * 1024,
                max_fuel_budget: 15_000,
                timeout: Some(Duration::from_millis(250)),
            };
            let _ = replay_bundle_offline_with_limits(&bundle, &reg, &cfg, None, limits);
        }

        // 5. Snippet compiler + preflight + RealmTemplate-pooled turn execution (bounded size).
        if s.len() <= 2048 {
            SANDBOX.with(|slot| {
                if let Some(sb) = slot
                    && let Ok(prep) = sb.prepare(s, "fuzz.ts")
                {
                    let _ = sb.run_prepared(&prep, JsonValue::Null);
                }
            });
        }
    }
});
