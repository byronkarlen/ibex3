//! Core REPL VM session, cached live-binding module loader, timers, and async evaluation engine.

use std::cell::RefCell;
use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use ibex_compile::{CompileOptions, ImportKind, compile_source, compile_with_resolver};
use ibex_heap::{CellHeader, CellKind, PromiseCell};
use ibex_value::Value;
use ibex_vm::promise::{
    PROMISE_FULFILLED, PROMISE_PENDING, PROMISE_REJECTED, alloc_promise, is_promise,
    resolve_promise, settle_promise,
};
use ibex_vm::{
    HostRoot, InterruptHandle, Vm, VmConfig, VmError, alloc_external_native_fn,
    register_named_external_native, restore_snapshot, save_snapshot,
};

use crate::module_loader::FsModuleResolver;
use crate::transform::{SyntaxMode, TransformedInput, is_incomplete, transform_repl_input};

const OP_IMPORT: u16 = 0;
const OP_SET_TIMEOUT: u16 = 1;
const OP_CLEAR_TIMEOUT: u16 = 2;
const OP_SET_INTERVAL: u16 = 3;
const OP_CLEAR_INTERVAL: u16 = 4;
const OP_QUEUE_MICROTASK: u16 = 5;
const MAX_ACTIVE_TIMERS: usize = 10_000;

fn repl_native_mod_id(vm: &mut Vm) -> u16 {
    register_named_external_native(vm, "ibex_repl", repl_native_dispatch)
}

/// Configuration for creating a [`Repl`] session.
#[derive(Clone, Debug)]
pub struct ReplConfig {
    pub mode: SyntaxMode,
    pub cwd: PathBuf,
    pub lockdown: bool,
    pub fuel_budget: u64,
    pub max_heap_bytes: usize,
    pub load_snapshot: Option<PathBuf>,
    pub color: bool,
}

impl Default for ReplConfig {
    fn default() -> Self {
        Self {
            mode: SyntaxMode::TypeScript,
            cwd: std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
            lockdown: true,
            fuel_budget: 0,
            max_heap_bytes: VmConfig::default().max_heap_bytes,
            load_snapshot: None,
            color: true,
        }
    }
}

/// Outcome of evaluating one complete REPL snippet.
#[derive(Debug)]
pub enum EvalOutcome {
    /// Empty or comment-only snippet (nothing printed, `_` unchanged).
    Empty,
    /// Completed with a JS value (already stored in `_` and formatted).
    Value {
        formatted: String,
        is_undefined: bool,
    },
    /// Top-level `await` remained pending with no active timers remaining.
    PendingPromise,
    /// Compile, runtime, rejection, fuel, or interrupt error.
    Error(String),
}

struct CachedModule {
    root: HostRoot,
    is_promise: bool,
}

struct TimerEntry {
    id: u32,
    due: Instant,
    interval: Option<Duration>,
    callback: HostRoot,
    args: Vec<HostRoot>,
}

struct ReplHostState {
    cwd: PathBuf,
    module_cache: HashMap<PathBuf, CachedModule>,
    module_order: Vec<PathBuf>,
    next_timer_id: u32,
    timers: Vec<TimerEntry>,
}

impl ReplHostState {
    fn new(cwd: PathBuf) -> Self {
        Self {
            cwd,
            module_cache: HashMap::new(),
            module_order: Vec::new(),
            next_timer_id: 1,
            timers: Vec::new(),
        }
    }
}

thread_local! {
    static ACTIVE_HOST: RefCell<Option<*const RefCell<ReplHostState>>> = const { RefCell::new(None) };
}

struct ActiveHostGuard {
    prev: Option<*const RefCell<ReplHostState>>,
}

impl ActiveHostGuard {
    fn enter(host: &RefCell<ReplHostState>) -> Self {
        let ptr = host as *const RefCell<ReplHostState>;
        let prev = ACTIVE_HOST.with(|slot| slot.replace(Some(ptr)));
        Self { prev }
    }
}

impl Drop for ActiveHostGuard {
    fn drop(&mut self) {
        ACTIVE_HOST.with(|slot| slot.replace(self.prev));
    }
}

fn with_active_host<R>(f: impl FnOnce(&RefCell<ReplHostState>) -> R) -> Option<R> {
    ACTIVE_HOST.with(|slot| {
        let ptr = (*slot.borrow())?;
        // Safety: `ActiveHostGuard` guarantees `ptr` points to the live `Repl::host` field
        // for the exact dynamic extent of the VM call on this thread.
        Some(f(unsafe { &*ptr }))
    })
}

/// Interactive `ibex3` REPL engine owning a live [`Vm`], cached module table, and timer loop.
pub struct Repl {
    pub vm: Vm,
    pub config: ReplConfig,
    host: Box<RefCell<ReplHostState>>,
    interrupt: Arc<AtomicBool>,
    interrupt_handle: InterruptHandle,
    declared_bindings: Vec<String>,
}

impl Repl {
    pub fn new(config: ReplConfig) -> Result<Self, String> {
        // Bootstrap runs with unlimited fuel; per-evaluation fuel budget is applied on each `eval`.
        let vm_cfg = VmConfig {
            lockdown: config.lockdown,
            allow_eval: true,
            fuel_budget: u64::MAX,
            max_heap_bytes: config.max_heap_bytes,
            ..VmConfig::default()
        };

        let vm = if let Some(ref snap_path) = config.load_snapshot {
            let bytes = fs::read(snap_path)
                .map_err(|e| format!("failed to read snapshot '{}': {e}", snap_path.display()))?;
            restore_snapshot(&bytes, vm_cfg)
                .map_err(|e| format!("failed to restore snapshot: {e}"))?
        } else {
            Vm::new(vm_cfg).map_err(|e| format!("failed to initialize VM: {e}"))?
        };

        let host = Box::new(RefCell::new(ReplHostState::new(config.cwd.clone())));
        let interrupt_handle = InterruptHandle::new();
        let mut vm = vm;
        vm.set_interrupt_handle(Some(interrupt_handle.clone()));
        let mut repl = Self {
            vm,
            config,
            host,
            interrupt: Arc::new(AtomicBool::new(false)),
            interrupt_handle,
            declared_bindings: Vec::new(),
        };
        repl.install_host_bindings()?;
        Ok(repl)
    }

    pub fn interrupt_flag(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.interrupt)
    }

    pub fn interrupt_handle(&self) -> InterruptHandle {
        self.interrupt_handle.clone()
    }

    pub fn reset(&mut self) -> Result<(), String> {
        let cfg = self.config.clone();
        let mut fresh = Self::new(cfg)?;
        self.interrupt_handle.clear();
        fresh.vm.set_interrupt_handle(Some(self.interrupt_handle.clone()));
        self.vm = fresh.vm;
        self.host = fresh.host;
        self.declared_bindings.clear();
        Ok(())
    }

    pub fn is_incomplete(&self, source: &str) -> bool {
        is_incomplete(source, self.config.mode)
    }

    pub fn declared_bindings(&self) -> &[String] {
        &self.declared_bindings
    }

    pub fn cached_modules(&self) -> Vec<PathBuf> {
        self.host.borrow().module_order.clone()
    }

    /// Clear cached modules (either a single resolved specifier or all cached modules).
    pub fn clear_module_cache(&mut self, specifier: Option<&str>) -> Result<usize, String> {
        if let Some(spec) = specifier {
            let resolver = FsModuleResolver::new(self.host.borrow().cwd.clone());
            let target = resolver
                .resolve_path(spec, None, ImportKind::Esm)
                .map_err(|e| e.to_string())?;
            let removed = {
                let mut h = self.host.borrow_mut();
                h.module_order.retain(|p| p != &target);
                h.module_cache.remove(&target)
            };
            if let Some(entry) = removed {
                self.vm.unpin_host_root(entry.root);
                Ok(1)
            } else {
                Ok(0)
            }
        } else {
            let entries: Vec<CachedModule> = {
                let mut h = self.host.borrow_mut();
                h.module_order.clear();
                h.module_cache.drain().map(|(_, v)| v).collect()
            };
            let count = entries.len();
            for entry in entries {
                self.vm.unpin_host_root(entry.root);
            }
            Ok(count)
        }
    }

    pub fn set_fuel_budget(&mut self, budget: u64) {
        self.config.fuel_budget = budget;
        self.vm
            .set_fuel_budget(if budget == 0 { u64::MAX } else { budget });
    }

    pub fn save_snapshot_to(&mut self, path: &Path) -> Result<usize, String> {
        let bytes = save_snapshot(&mut self.vm).map_err(|e| format!("snapshot failed: {e}"))?;
        let len = bytes.len();
        fs::write(path, &bytes)
            .map_err(|e| format!("failed to write '{}': {e}", path.display()))?;
        Ok(len)
    }

    fn install_host_bindings(&mut self) -> Result<(), String> {
        let mod_id = repl_native_mod_id(&mut self.vm);

        let defs: &[(&str, u16, bool)] = &[
            ("__ibex_repl_import", OP_IMPORT, false),
            ("setTimeout", OP_SET_TIMEOUT, true),
            ("clearTimeout", OP_CLEAR_TIMEOUT, true),
            ("setInterval", OP_SET_INTERVAL, true),
            ("clearInterval", OP_CLEAR_INTERVAL, true),
            ("queueMicrotask", OP_QUEUE_MICROTASK, true),
        ];

        for &(name, op_id, enumerable) in defs {
            let fn_ptr = alloc_external_native_fn(&mut self.vm, name, mod_id, op_id)
                .map_err(|_| "out of memory installing REPL host functions".to_string())?;
            let fn_val = Value::from_object(fn_ptr);
            self.define_global_prop(name, fn_val, true, enumerable, true)?;
        }

        // Install non-enumerable JS helpers `__ibex_repl_def`, `__ibex_repl_bind_import`,
        // `__ibex_repl_ret`, `_`, and `_error`, and hide `__ibex_repl_import` from enumeration.
        let bootstrap = r#"
Object.defineProperty(globalThis, "__ibex_repl_import", {
    enumerable: false,
    writable: false,
    configurable: true,
});
Object.defineProperty(globalThis, "__ibex_repl_def", {
    value: function(name, val) {
        Object.defineProperty(globalThis, name, {
            value: val,
            writable: true,
            enumerable: true,
            configurable: true,
        });
    },
    writable: false,
    enumerable: false,
    configurable: true,
});
Object.defineProperty(globalThis, "__ibex_repl_bind_import", {
    value: function(localName, ns, exportName) {
        if (ns == null || !(exportName in ns)) {
            throw new SyntaxError("The requested module does not provide an export named '" + exportName + "'");
        }
        Object.defineProperty(globalThis, localName, {
            get: function() { return ns[exportName]; },
            enumerable: true,
            configurable: true,
        });
    },
    writable: false,
    enumerable: false,
    configurable: true,
});
Object.defineProperty(globalThis, "__ibex_repl_ret", {
    value: undefined,
    writable: true,
    enumerable: false,
    configurable: true,
});
Object.defineProperty(globalThis, "_", {
    value: undefined,
    writable: true,
    enumerable: false,
    configurable: true,
});
Object.defineProperty(globalThis, "_error", {
    value: undefined,
    writable: true,
    enumerable: false,
    configurable: true,
});
"#;
        let ibc = compile_source(
            bootstrap,
            &CompileOptions {
                is_typescript: false,
                is_script: true,
                filename: "<repl-bootstrap>.js".into(),
                ..CompileOptions::default()
            },
        )
        .map_err(|e| format!("REPL bootstrap compile failed: {e}"))?;
        self.vm
            .run_module(ibc)
            .map_err(|e| format!("REPL bootstrap runtime failed: {e}"))?;

        // Wire `eval()` inside the REPL with completion-value support!
        self.vm.eval_compiler = Some(Box::new(|vm, src| {
            let transformed = match transform_repl_input(src, SyntaxMode::JavaScript) {
                Ok(TransformedInput::Empty) => return Ok(Value::UNDEFINED),
                Ok(TransformedInput::Program { source, .. }) => source,
                Err(e) => return Err(vm.make_syntax_error(&e)),
            };
            let ibc = compile_source(
                &transformed,
                &CompileOptions {
                    is_typescript: false,
                    is_script: true,
                    filename: "<eval>.js".into(),
                    ..CompileOptions::default()
                },
            )
            .map_err(|e| vm.make_syntax_error(&e.to_string()))?;
            vm.run_module(ibc).map_err(|e| match e {
                VmError::Thrown(_) => vm.roots.pending_exception,
                VmError::BudgetExceeded => {
                    vm.state.status = ibex_vm::abi::DISPATCH_BUDGET;
                    Value::UNDEFINED
                }
                VmError::OutOfMemory => {
                    vm.state.status = ibex_vm::abi::DISPATCH_OOM;
                    Value::UNDEFINED
                }
                other => vm.make_type_error(&other.to_string()),
            })?;
            let ret = vm.get_global("__ibex_repl_ret");
            let atom = vm.roots.atoms.intern("__ibex_repl_ret");
            let g = vm.roots.intrinsics.global_obj;
            let _ = ibex_vm::object::put_own_prop_with_attrs(
                vm,
                g,
                atom,
                Value::UNDEFINED,
                ibex_vm::shape::PROP_WRITABLE | ibex_vm::shape::PROP_CONFIGURABLE,
            );
            Ok(ret)
        }));

        Ok(())
    }

    fn define_global_prop(
        &mut self,
        name: &str,
        val: Value,
        writable: bool,
        enumerable: bool,
        configurable: bool,
    ) -> Result<(), String> {
        let mut scope = self.vm.root_scope();
        let h_val = scope.root(val);
        let vm = scope.vm();
        let g = vm.roots.intrinsics.global_obj;
        let atom = vm.roots.atoms.intern(name);
        let v_live = scope.get(h_val);
        let mut attrs = 0u8;
        if writable {
            attrs |= ibex_vm::shape::PROP_WRITABLE;
        }
        if enumerable {
            attrs |= ibex_vm::shape::PROP_ENUMERABLE;
        }
        if configurable {
            attrs |= ibex_vm::shape::PROP_CONFIGURABLE;
        }
        ibex_vm::object::put_own_prop_with_attrs(scope.vm(), g, atom, v_live, attrs)
            .map_err(|_| format!("failed to define global '{name}'"))
    }

    /// Evaluate a complete JS/TS snippet in the live REPL VM.
    pub fn eval(&mut self, source: &str) -> EvalOutcome {
        self.interrupt.store(false, Ordering::SeqCst);
        self.interrupt_handle.clear();

        // Reset fuel counter per evaluation if a fuel budget is active so each REPL turn gets
        // the configured budget.
        if self.config.fuel_budget > 0 {
            self.vm.set_fuel_budget(self.config.fuel_budget);
        }

        let (wrapped, is_async, new_names) = match transform_repl_input(source, self.config.mode) {
            Ok(TransformedInput::Empty) => return EvalOutcome::Empty,
            Ok(TransformedInput::Program {
                source,
                is_async,
                declared_names,
            }) => (source, is_async, declared_names),
            Err(e) => return EvalOutcome::Error(format!("SyntaxError: {e}")),
        };

        let ibc = match compile_source(
            &wrapped,
            &CompileOptions {
                is_typescript: self.config.mode.is_typescript(),
                is_script: true,
                filename: self.config.mode.filename().into(),
                ..CompileOptions::default()
            },
        ) {
            Ok(b) => b,
            Err(e) => return EvalOutcome::Error(format!("CompileError: {e}")),
        };

        let _guard = ActiveHostGuard::enter(&self.host);

        let run_res = self.vm.run_module(ibc);
        if let Err(err) = run_res {
            let msg = self.record_and_format_vm_error(err);
            return EvalOutcome::Error(msg);
        }

        let ret = self.vm.get_global("__ibex_repl_ret");
        let _ = self.define_global_prop("__ibex_repl_ret", Value::UNDEFINED, true, false, true);

        // Record newly declared names for tab completion.
        for name in new_names {
            if !self.declared_bindings.iter().any(|n| n == &name) {
                self.declared_bindings.push(name);
            }
        }

        if is_async && is_promise(&self.vm, ret) {
            let root = self.vm.pin_host_root(ret, 0);
            let settled = self.await_promise_with_timers(&root);
            self.vm.unpin_host_root(root);
            match settled {
                AwaitOutcome::Fulfilled(val) => {
                    let _ = self.vm.set_global("_", val);
                    let formatted =
                        crate::format::format_repl_value(&mut self.vm, val, self.config.color);
                    EvalOutcome::Value {
                        formatted,
                        is_undefined: val.is_undefined(),
                    }
                }
                AwaitOutcome::Rejected(reason) => {
                    let _ = self.vm.set_global("_error", reason);
                    let formatted =
                        crate::format::format_repl_error(&mut self.vm, reason, self.config.color);
                    EvalOutcome::Error(format!("Uncaught {formatted}"))
                }
                AwaitOutcome::Pending => EvalOutcome::PendingPromise,
                AwaitOutcome::Error(msg) => EvalOutcome::Error(msg),
            }
        } else {
            // Even for sync expressions, drain any immediately due 0ms timers & microtasks?
            // Microtasks already drained inside `run_module`; keep `ret` intact (including if the
            // user wrote `Promise.resolve(42)` without `await`!).
            let _ = self.vm.set_global("_", ret);
            let formatted = crate::format::format_repl_value(&mut self.vm, ret, self.config.color);
            EvalOutcome::Value {
                formatted,
                is_undefined: ret.is_undefined(),
            }
        }
    }

    /// Evaluate a `.js`/`.ts` file into the current REPL session (for `.load` and `--file`).
    pub fn load_file(&mut self, path: &Path) -> EvalOutcome {
        let resolved = if path.is_absolute() {
            path.to_path_buf()
        } else {
            self.config.cwd.join(path)
        };
        let src = match fs::read_to_string(&resolved) {
            Ok(s) => s,
            Err(e) => {
                return EvalOutcome::Error(format!("failed to read '{}': {e}", resolved.display()));
            }
        };
        let prev_mode = self.config.mode;
        if let Some(ext) = resolved.extension().and_then(|e| e.to_str()) {
            match ext.to_ascii_lowercase().as_str() {
                "tsx" => self.config.mode = SyntaxMode::Tsx,
                "ts" | "mts" | "cts" => self.config.mode = SyntaxMode::TypeScript,
                "js" | "mjs" | "cjs" => self.config.mode = SyntaxMode::JavaScript,
                _ => {}
            }
        }
        let outcome = self.eval(&src);
        self.config.mode = prev_mode;
        outcome
    }

    /// Compile an input snippet and summarize its `.ibc` bytecode (for `.bytecode`).
    pub fn inspect_bytecode(&self, source: &str) -> Result<String, String> {
        let wrapped = match transform_repl_input(source, self.config.mode)? {
            TransformedInput::Empty => return Ok("(empty input)".to_string()),
            TransformedInput::Program { source, .. } => source,
        };
        let ibc = compile_source(
            &wrapped,
            &CompileOptions {
                is_typescript: self.config.mode.is_typescript(),
                is_script: true,
                filename: self.config.mode.filename().into(),
                ..CompileOptions::default()
            },
        )
        .map_err(|e| format!("CompileError: {e}"))?;
        let view = ibex_bc::verify_module_header(&ibc).map_err(|e| e.to_string())?;
        let mut out = format!(
            "IBC module: {} bytes, {} function(s), {} string(s), {} constant(s), entry=fn#{}\n",
            ibc.len(),
            view.header.num_functions,
            view.header.num_strings,
            view.header.num_consts,
            view.header.entry_func
        );
        for fid in 0..view.header.num_functions {
            if let Some(meta) = view.function_meta(fid) {
                let name = view
                    .string_entry(meta.name_str)
                    .and_then(|e| {
                        (!e.is_two_byte)
                            .then(|| std::str::from_utf8(e.raw).ok())
                            .flatten()
                    })
                    .unwrap_or("<anon>");
                out.push_str(&format!(
                    "  fn#{fid} {name}: {} bytes, {} regs, {} params, {} ics, {} upvals\n",
                    meta.code_len, meta.num_regs, meta.num_params, meta.num_ics, meta.num_upvalues
                ));
            }
        }
        Ok(out)
    }

    fn record_and_format_vm_error(&mut self, err: VmError) -> String {
        match err {
            VmError::Thrown(fallback) => {
                let exc = self.vm.roots.pending_exception;
                if !exc.is_undefined() {
                    let _ = self.vm.set_global("_error", exc);
                    let formatted =
                        crate::format::format_repl_error(&mut self.vm, exc, self.config.color);
                    format!("Uncaught {formatted}")
                } else {
                    format!("Uncaught {fallback}")
                }
            }
            VmError::BudgetExceeded => {
                if self.vm.interrupted_abort() || self.interrupt.load(Ordering::SeqCst) {
                    "Interrupted (Ctrl-C)".to_string()
                } else if let Some(ctx) = self.vm.last_stop_context() {
                    format!("Error: {}", ctx.format_summary())
                } else {
                    "Error: fuel budget exceeded".to_string()
                }
            }
            VmError::OutOfMemory => {
                if let Some(ctx) = self.vm.last_stop_context() {
                    format!("Error: {}", ctx.format_summary())
                } else {
                    "Error: heap memory limit exceeded".to_string()
                }
            }
            other => format!("Error: {other}"),
        }
    }

    fn await_promise_with_timers(&mut self, promise_root: &HostRoot) -> AwaitOutcome {
        loop {
            if self.interrupt.load(Ordering::SeqCst) {
                return AwaitOutcome::Error("Interrupted (Ctrl-C)".to_string());
            }

            if let Err(e) = self.vm.drain_microtasks() {
                return AwaitOutcome::Error(self.record_and_format_vm_error(e));
            }

            let Some(val) = self.vm.read_host_root(promise_root) else {
                return AwaitOutcome::Error("internal error: lost promise root".to_string());
            };
            match inspect_promise(&self.vm, val) {
                Some(PromiseState::Fulfilled(v)) => return AwaitOutcome::Fulfilled(v),
                Some(PromiseState::Rejected(r)) => return AwaitOutcome::Rejected(r),
                Some(PromiseState::Pending) => {}
                None => return AwaitOutcome::Fulfilled(val),
            }

            // Fire any due timers.
            let now = Instant::now();
            let fired = self.fire_due_timers(now);
            if let Err(msg) = fired {
                return AwaitOutcome::Error(msg);
            }
            if fired.unwrap_or(false) {
                continue;
            }

            // Find next upcoming timer, if any.
            let next_due = self.host.borrow().timers.iter().map(|t| t.due).min();
            let Some(due) = next_due else {
                return AwaitOutcome::Pending;
            };

            let remaining = due.saturating_duration_since(Instant::now());
            let sleep_for = remaining.min(Duration::from_millis(25));
            if !sleep_for.is_zero() {
                std::thread::sleep(sleep_for);
            }
        }
    }

    fn fire_due_timers(&mut self, now: Instant) -> Result<bool, String> {
        // Extract due timer IDs first so we never hold `self.host` borrowed across JS callbacks.
        let due_ids: Vec<u32> = self
            .host
            .borrow()
            .timers
            .iter()
            .filter(|t| t.due <= now)
            .map(|t| t.id)
            .collect();

        if due_ids.is_empty() {
            return Ok(false);
        }

        for id in due_ids {
            // Re-check in case an earlier callback called `clearTimeout(id)`!
            let maybe_call = {
                let mut h = self.host.borrow_mut();
                if let Some(pos) = h.timers.iter().position(|t| t.id == id) {
                    if let Some(interval) = h.timers[pos].interval {
                        h.timers[pos].due = Instant::now() + interval;
                        let cb_val = self
                            .vm
                            .read_host_root(&h.timers[pos].callback)
                            .unwrap_or(Value::UNDEFINED);
                        let args: Vec<Value> = h.timers[pos]
                            .args
                            .iter()
                            .map(|r| self.vm.read_host_root(r).unwrap_or(Value::UNDEFINED))
                            .collect();
                        Some((cb_val, args, None))
                    } else {
                        let entry = h.timers.remove(pos);
                        let cb_val = self
                            .vm
                            .read_host_root(&entry.callback)
                            .unwrap_or(Value::UNDEFINED);
                        let args: Vec<Value> = entry
                            .args
                            .iter()
                            .map(|r| self.vm.read_host_root(r).unwrap_or(Value::UNDEFINED))
                            .collect();
                        Some((cb_val, args, Some((entry.callback, entry.args))))
                    }
                } else {
                    None
                }
            };

            let Some((cb_val, args, to_unpin)) = maybe_call else {
                continue;
            };

            let call_res = self.vm.call_value(cb_val, Value::UNDEFINED, &args);

            if let Some((cb_root, arg_roots)) = to_unpin {
                self.vm.unpin_host_root(cb_root);
                for r in arg_roots {
                    self.vm.unpin_host_root(r);
                }
            }

            if let Err(exc) = call_res {
                let _ = self.vm.set_global("_error", exc);
                let formatted =
                    crate::format::format_repl_error(&mut self.vm, exc, self.config.color);
                return Err(format!("Uncaught {formatted}"));
            }
        }

        Ok(true)
    }
}

enum AwaitOutcome {
    Fulfilled(Value),
    Rejected(Value),
    Pending,
    Error(String),
}

pub enum PromiseState {
    Pending,
    Fulfilled(Value),
    Rejected(Value),
}

pub fn inspect_promise(vm: &Vm, val: Value) -> Option<PromiseState> {
    let ptr = val.as_ptr().filter(|_| val.is_object())?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Promise) {
        return None;
    }
    let pr = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const PromiseCell) };
    match pr.header.aux() {
        PROMISE_PENDING => Some(PromiseState::Pending),
        PROMISE_FULFILLED => Some(PromiseState::Fulfilled(vm.unpack_small_value(pr.result))),
        PROMISE_REJECTED => Some(PromiseState::Rejected(vm.unpack_small_value(pr.result))),
        _ => Some(PromiseState::Pending),
    }
}

// ---- ExternalNativeFn dispatcher for REPL host functions ----

fn repl_native_dispatch(
    vm: &mut Vm,
    _this: Value,
    args: &[Value],
    op_id: u16,
) -> Result<Value, Value> {
    match op_id {
        OP_IMPORT => native_repl_import(vm, args),
        OP_SET_TIMEOUT => native_set_timer(vm, args, false),
        OP_CLEAR_TIMEOUT => native_clear_timer(vm, args),
        OP_SET_INTERVAL => native_set_timer(vm, args, true),
        OP_CLEAR_INTERVAL => native_clear_timer(vm, args),
        OP_QUEUE_MICROTASK => native_queue_microtask(vm, args),
        _ => Err(vm.make_type_error("unknown REPL host op")),
    }
}

fn make_rejected_promise(vm: &mut Vm, reason: Value) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_reason = scope.root(reason);
    let p = alloc_promise(scope.vm()).map_err(|_| Value::UNDEFINED)?;
    let h_p = scope.root(Value::from_object(p));
    let reason_live = scope.get(h_reason);
    let p_live = scope.get_ptr(h_p);
    settle_promise(scope.vm(), p_live, PROMISE_REJECTED, reason_live)
        .map_err(|_| Value::UNDEFINED)?;
    Ok(scope.get(h_p))
}

fn make_resolved_promise(vm: &mut Vm, value: Value) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_val = scope.root(value);
    let p = alloc_promise(scope.vm()).map_err(|_| Value::UNDEFINED)?;
    let h_p = scope.root(Value::from_object(p));
    let val_live = scope.get(h_val);
    let p_live = scope.get_ptr(h_p);
    resolve_promise(scope.vm(), p_live, val_live).map_err(|_| Value::UNDEFINED)?;
    Ok(scope.get(h_p))
}

fn native_repl_import(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let spec_val = args.first().copied().unwrap_or(Value::UNDEFINED);
    let spec = vm.format_value(spec_val);

    let Some(cwd) = with_active_host(|h| h.borrow().cwd.clone()) else {
        let err = vm.make_type_error("REPL module loader is not active");
        return make_rejected_promise(vm, err);
    };

    let mut resolver = FsModuleResolver::new(cwd);
    let canonical = match resolver.resolve_path(&spec, None, ImportKind::Esm) {
        Ok(p) => p,
        Err(e) => {
            let err = vm.make_error_with_proto(
                vm.roots.intrinsics.error_proto,
                "Error",
                &format!("Cannot find module '{spec}': {e}"),
            );
            return make_rejected_promise(vm, err);
        }
    };

    // Check cache first (evicting any previously rejected pending promise).
    let cached_val = with_active_host(|h| {
        let h = h.borrow();
        h.module_cache
            .get(&canonical)
            .and_then(|c| vm.read_host_root(&c.root).map(|v| (v, c.is_promise)))
    })
    .flatten();

    if let Some((val, is_prom)) = cached_val {
        if is_prom {
            if matches!(inspect_promise(vm, val), Some(PromiseState::Rejected(_))) {
                // Evict rejected module so retries recompile.
                let removed = with_active_host(|h| {
                    let mut h = h.borrow_mut();
                    h.module_order.retain(|p| p != &canonical);
                    h.module_cache.remove(&canonical)
                })
                .flatten();
                if let Some(entry) = removed {
                    vm.unpin_host_root(entry.root);
                }
            } else {
                return Ok(val);
            }
        } else {
            return make_resolved_promise(vm, val);
        }
    }

    let entry_str = canonical.to_string_lossy().into_owned();
    let is_ts = matches!(
        canonical
            .extension()
            .and_then(|e| e.to_str())
            .map(|s| s.to_ascii_lowercase())
            .as_deref(),
        Some("ts" | "tsx" | "mts" | "cts")
    );
    let opts = CompileOptions {
        is_typescript: is_ts,
        is_script: false,
        filename: entry_str.clone(),
        return_module_namespace: true,
        ..CompileOptions::default()
    };

    let ibc = match compile_with_resolver(&entry_str, &mut resolver, &opts) {
        Ok(bytes) => bytes,
        Err(e) => {
            let err = vm.make_syntax_error(&e.to_string());
            return make_rejected_promise(vm, err);
        }
    };

    match vm.run_module(ibc) {
        Ok(result_val) => {
            if is_promise(vm, result_val) {
                match inspect_promise(vm, result_val) {
                    Some(PromiseState::Fulfilled(ns)) => {
                        let root = vm.pin_host_root(ns, 0);
                        cache_module(
                            canonical,
                            CachedModule {
                                root,
                                is_promise: false,
                            },
                        );
                        make_resolved_promise(vm, ns)
                    }
                    Some(PromiseState::Rejected(_)) => {
                        // Do not cache rejected modules.
                        Ok(result_val)
                    }
                    _ => {
                        let root = vm.pin_host_root(result_val, 0);
                        cache_module(
                            canonical,
                            CachedModule {
                                root,
                                is_promise: true,
                            },
                        );
                        Ok(result_val)
                    }
                }
            } else {
                let root = vm.pin_host_root(result_val, 0);
                cache_module(
                    canonical,
                    CachedModule {
                        root,
                        is_promise: false,
                    },
                );
                make_resolved_promise(vm, result_val)
            }
        }
        Err(VmError::Thrown(fallback)) => {
            let exc = if !vm.roots.pending_exception.is_undefined() {
                vm.roots.pending_exception
            } else {
                vm.make_error_with_proto(vm.roots.intrinsics.error_proto, "Error", &fallback)
            };
            make_rejected_promise(vm, exc)
        }
        Err(other) => {
            let err = vm.make_error_with_proto(
                vm.roots.intrinsics.error_proto,
                "Error",
                &other.to_string(),
            );
            make_rejected_promise(vm, err)
        }
    }
}

fn cache_module(path: PathBuf, entry: CachedModule) {
    with_active_host(|h| {
        let mut h = h.borrow_mut();
        if !h.module_cache.contains_key(&path) {
            h.module_order.push(path.clone());
        }
        h.module_cache.insert(path, entry);
    });
}

fn native_set_timer(vm: &mut Vm, args: &[Value], repeat: bool) -> Result<Value, Value> {
    let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !ibex_vm::proxy::is_callable(vm, cb) {
        return Err(vm.make_type_error("setTimeout/setInterval callback must be a function"));
    }
    let delay_ms = args
        .get(1)
        .and_then(|v| v.as_f64())
        .filter(|n| n.is_finite() && *n > 0.0)
        .unwrap_or(0.0);
    let dur = Duration::from_secs_f64((delay_ms / 1000.0).min(86_400.0));
    let due = Instant::now() + dur;

    let host_check = with_active_host(|h| h.borrow().timers.len());
    let Some(active_count) = host_check else {
        return Err(vm.make_type_error("REPL timer host is not active"));
    };
    if active_count >= MAX_ACTIVE_TIMERS {
        return Err(vm.make_range_error("too many active timers"));
    }

    let cb_root = vm.pin_host_root(cb, 0);
    let extra_roots: Vec<HostRoot> = args
        .iter()
        .skip(2)
        .map(|&v| vm.pin_host_root(v, 0))
        .collect();

    let id = with_active_host(|h| {
        let mut h = h.borrow_mut();
        let id = h.next_timer_id;
        h.next_timer_id = h.next_timer_id.wrapping_add(1).max(1);
        h.timers.push(TimerEntry {
            id,
            due,
            interval: if repeat {
                Some(dur.max(Duration::from_millis(1)))
            } else {
                None
            },
            callback: cb_root,
            args: extra_roots,
        });
        id
    })
    .unwrap();

    Ok(Value::from_f64(id as f64))
}

fn native_clear_timer(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let Some(id_f) = args.first().and_then(|v| v.as_f64()) else {
        return Ok(Value::UNDEFINED);
    };
    if !id_f.is_finite() || id_f <= 0.0 {
        return Ok(Value::UNDEFINED);
    }
    let id = id_f as u32;
    let removed = with_active_host(|h| {
        let mut h = h.borrow_mut();
        h.timers
            .iter()
            .position(|t| t.id == id)
            .map(|pos| h.timers.remove(pos))
    })
    .flatten();
    if let Some(entry) = removed {
        vm.unpin_host_root(entry.callback);
        for r in entry.args {
            vm.unpin_host_root(r);
        }
    }
    Ok(Value::UNDEFINED)
}

fn native_queue_microtask(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !ibex_vm::proxy::is_callable(vm, cb) {
        return Err(vm.make_type_error("queueMicrotask callback must be a function"));
    }
    // Schedule via an already-resolved Promise `.then(cb)` using a microtask job directly.
    let mut scope = vm.root_scope();
    let h_cb = scope.root(cb);
    let p = alloc_promise(scope.vm()).map_err(|_| Value::UNDEFINED)?;
    let h_p = scope.root(Value::from_object(p));
    let p_live = scope.get_ptr(h_p);
    resolve_promise(scope.vm(), p_live, Value::UNDEFINED).map_err(|_| Value::UNDEFINED)?;
    let p_val = scope.get(h_p);
    let then_atom = scope.vm().roots.atoms.intern("then");
    let then_fn = ibex_vm::object::get_prop_by_atom(scope.vm(), p_val, then_atom);
    let cb_live = scope.get(h_cb);
    let _ = scope.vm().call_value(then_fn, p_val, &[cb_live]);
    Ok(Value::UNDEFINED)
}
