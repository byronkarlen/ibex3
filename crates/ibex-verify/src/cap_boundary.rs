//! `HostBoundary` adapter bridging Exact3 `exact:*` virtual capability imports
//! (`ibex_vm::modules_rt::CapabilityResolver`) onto `ToolRegistry::build_callback` +
//! `ToolRuntimeState` so `exact:*` modules share stack capture, fault injection, effect/taint
//! policies, and journal recording identically with `tools.*` (`LLP 0018.000 §2.2`).
//!
//! @ref LLP 0018.000#22-testworld-hostmodel--hostboundary-cratesibex-verify — VerifyCapabilityResolver bridging exact:* imports

use crate::verify_rt::{ToolHandler, ToolMeta, ToolRegistry, ToolRuntimeState};
use ibex_seam::direct::{new_plain_object, set_plain_prop};
use ibex_value::Value;
use ibex_vm::Vm;
use ibex_vm::modules_rt::CapabilityResolver;
use std::collections::HashSet;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

/// One exported function bound under a virtual `exact:*` capability specifier.
#[derive(Clone)]
pub struct CapabilityExport {
    /// Virtual specifier imported by guest modules, e.g. `"exact:kv"` or `"exact:auth"`.
    pub cap_spec: String,
    /// Named property exported from that virtual namespace, e.g. `"get"` or `"default"`.
    pub export_name: String,
    /// Policy & schema metadata (tool name recorded in journals as e.g. `"exact:kv.get"`).
    pub meta: ToolMeta,
    /// Host handler invoked when the guest calls the imported capability.
    pub handler: ToolHandler,
}

/// [`CapabilityResolver`] implementation used inside `TestWorld` to resolve `exact:*` virtual
/// imports through the exact same `ToolRegistry::build_callback` pipeline as `tools.*`.
pub struct VerifyCapabilityResolver {
    allowed_specs: HashSet<String>,
    exports: Vec<CapabilityExport>,
    tool_state: Arc<Mutex<ToolRuntimeState>>,
    minted_caps: Arc<AtomicUsize>,
}

impl VerifyCapabilityResolver {
    pub fn new(
        exports: Vec<CapabilityExport>,
        tool_state: Arc<Mutex<ToolRuntimeState>>,
        minted_caps: Arc<AtomicUsize>,
    ) -> Self {
        let allowed_specs = exports.iter().map(|e| e.cap_spec.clone()).collect();
        Self {
            allowed_specs,
            exports,
            tool_state,
            minted_caps,
        }
    }
}

impl CapabilityResolver for VerifyCapabilityResolver {
    fn allows(&self, _package_id: &str, cap_spec: &str) -> bool {
        self.allowed_specs.contains(cap_spec)
    }

    fn resolve(&mut self, vm: &mut Vm, _package_id: &str, cap_spec: &str) -> Result<Value, Value> {
        let matching: Vec<&CapabilityExport> = self
            .exports
            .iter()
            .filter(|e| e.cap_spec == cap_spec)
            .collect();
        if matching.is_empty() {
            return Err(vm.make_cap_denied_error(
                "cap_not_granted",
                cap_spec,
                &format!("capability '{cap_spec}' not granted in TestWorld"),
            ));
        }

        let ns = new_plain_object(vm, matching.len().max(4) as u16)
            .map_err(|e| vm.make_type_error(&e.to_string()))?;
        let mut scope = vm.root_scope();
        let h_ns = scope.root(ns);

        for exp in matching {
            let cb = ToolRegistry::build_callback(
                exp.meta.clone(),
                Arc::clone(&exp.handler),
                Arc::clone(&self.tool_state),
            );
            let (fn_val, _slot) = scope
                .vm()
                .mint_host_cap(&exp.meta.name, cb)
                .map_err(|e| scope.vm().make_type_error(&e.to_string()))?;
            self.minted_caps.fetch_add(1, Ordering::Relaxed);
            let h_fn = scope.root(fn_val);
            let live_ns = scope.get(h_ns);
            let live_fn = scope.get(h_fn);
            set_plain_prop(scope.vm(), live_ns, &exp.export_name, live_fn)
                .map_err(|e| scope.vm().make_type_error(&e.to_string()))?;
        }

        let final_ns = scope.get(h_ns);
        if let Some(ptr) = final_ns.as_ptr() {
            ibex_vm::descriptor::freeze_object(scope.vm(), ptr);
        }
        Ok(final_ns)
    }
}
