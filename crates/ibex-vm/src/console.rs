//! Complete `console` implementation (`log`, `info`, `warn`, `error`, `debug`, `dir`, `table`,
//! `assert`, `time`/`timeEnd`/`timeLog`, `trace`, `count`/`countReset`) with cycle-safe bounded
//! inspection, `stderr` routing for `warn`/`error`, and separation from ECMA-like `print()`.
//!
//! @ref LLP 0014.000#24-shared-cycle-safe-formatter-inspect_fmtrs-shapetable-type-sketches--complete-console — console completeness & print separation

use crate::array::{array_get, array_len};
use crate::builtins::BuiltinId;
use crate::host::ConsoleLevel;
use crate::inspect_fmt::{InspectFormatOptions, format_console_args, format_inspect};
use crate::object::{alloc_native_fn, put_own_prop_unchecked, read_own_slot};
use crate::shape::PROP_ENUMERABLE;
use crate::stack_trace::format_stack_trace;
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind, ObjectCell, OutOfMemory};
use ibex_value::{HeapPtr32, Value};
use std::collections::HashMap;

pub const CONSOLE_LOG_TAG: u32 = 0;
pub const CONSOLE_INFO_TAG: u32 = 1;
pub const CONSOLE_WARN_TAG: u32 = 2;
pub const CONSOLE_ERROR_TAG: u32 = 3;
pub const CONSOLE_DEBUG_TAG: u32 = 4;
pub const CONSOLE_DIR_TAG: u32 = 5;
pub const CONSOLE_TABLE_TAG: u32 = 6;
pub const CONSOLE_ASSERT_TAG: u32 = 7;
pub const CONSOLE_TIME_TAG: u32 = 8;
pub const CONSOLE_TIME_END_TAG: u32 = 9;
pub const CONSOLE_TIME_LOG_TAG: u32 = 10;
pub const CONSOLE_TRACE_TAG: u32 = 11;
pub const CONSOLE_COUNT_TAG: u32 = 12;
pub const CONSOLE_COUNT_RESET_TAG: u32 = 13;
/// Distinct `bound_cap` tag for `globalThis.print(...)`, preserving ECMA `ToString`-like output.
pub const PRINT_RAW_TAG: u32 = 0x100;

const MAX_CONSOLE_TIMERS: usize = 64;
const MAX_CONSOLE_COUNTERS: usize = 64;

/// Bounded per-realm `console.time` / `console.count` state (cleared on `reset_from_template`).
#[derive(Clone, Debug, Default)]
pub struct ConsoleState {
    pub timers: HashMap<String, f64>,
    pub counters: HashMap<String, u64>,
}

impl ConsoleState {
    pub fn clear(&mut self) {
        self.timers.clear();
        self.counters.clear();
    }
}

/// Install all `console.*` methods onto `console_obj` during realm initialization.
pub fn install_console_methods(vm: &mut Vm, console_obj: HeapPtr32) -> Result<(), OutOfMemory> {
    let methods: &[(&str, u32)] = &[
        ("log", CONSOLE_LOG_TAG),
        ("info", CONSOLE_INFO_TAG),
        ("warn", CONSOLE_WARN_TAG),
        ("error", CONSOLE_ERROR_TAG),
        ("debug", CONSOLE_DEBUG_TAG),
        ("dir", CONSOLE_DIR_TAG),
        ("table", CONSOLE_TABLE_TAG),
        ("assert", CONSOLE_ASSERT_TAG),
        ("time", CONSOLE_TIME_TAG),
        ("timeEnd", CONSOLE_TIME_END_TAG),
        ("timeLog", CONSOLE_TIME_LOG_TAG),
        ("trace", CONSOLE_TRACE_TAG),
        ("count", CONSOLE_COUNT_TAG),
        ("countReset", CONSOLE_COUNT_RESET_TAG),
    ];
    let mut scope = vm.root_scope();
    let h_console = scope.root(Value::from_object(console_obj));
    for &(name, tag) in methods {
        let f = alloc_native_fn(scope.vm(), BuiltinId::Print as u32, name, tag)?;
        let c = scope.get_ptr(h_console);
        let atom = scope.vm().roots.atoms.intern(name);
        put_own_prop_unchecked(scope.vm(), c, atom, Value::from_object(f))?;
    }
    Ok(())
}

fn emit_console_line(vm: &mut Vm, level: ConsoleLevel, line: &str, raw_print: bool) {
    if let Some(console) = vm.host_env.console.clone() {
        console.emit(level, line);
    } else if let Some(mut sink) = vm.print_sink.take() {
        sink(line);
        vm.print_sink = Some(sink);
    } else if !raw_print && matches!(level, ConsoleLevel::Warn | ConsoleLevel::Error) {
        eprintln!("{line}");
    } else {
        println!("{line}");
    }
}

fn label_from_arg(vm: &Vm, args: &[Value]) -> String {
    match args.first().copied() {
        Some(v) if !v.is_undefined() => {
            let opts = InspectFormatOptions {
                max_depth: 1,
                max_bytes: 128,
                max_string_len: 128,
                ..InspectFormatOptions::console()
            };
            format_inspect(vm, v, &opts)
        }
        _ => "default".to_owned(),
    }
}

/// Dispatch `globalThis.print(...)` and all `console.*` methods.
pub fn dispatch_print_or_console(
    vm: &mut Vm,
    args: &[Value],
    bound_cap: u32,
) -> Result<Value, Value> {
    if bound_cap == PRINT_RAW_TAG {
        let line = vm.format_diagnostic_line(args);
        emit_console_line(vm, ConsoleLevel::Log, &line, true);
        return Ok(Value::UNDEFINED);
    }

    match bound_cap {
        CONSOLE_LOG_TAG | CONSOLE_INFO_TAG | CONSOLE_WARN_TAG | CONSOLE_ERROR_TAG
        | CONSOLE_DEBUG_TAG => {
            let line = format_console_args(vm, args, &InspectFormatOptions::console());
            let level = ConsoleLevel::from_bound_cap(bound_cap);
            emit_console_line(vm, level, &line, false);
        }
        CONSOLE_DIR_TAG => {
            let val = args.first().copied().unwrap_or(Value::UNDEFINED);
            let opts = InspectFormatOptions {
                max_depth: 6,
                quote_top_level_strings: true,
                ..InspectFormatOptions::default()
            };
            let line = format_inspect(vm, val, &opts);
            emit_console_line(vm, ConsoleLevel::Log, &line, false);
        }
        CONSOLE_TABLE_TAG => {
            if vm.charge_runtime_fuel(1).is_err() {
                return Err(Value::UNDEFINED);
            }
            let val = args.first().copied().unwrap_or(Value::UNDEFINED);
            let line = format_console_table(vm, val);
            emit_console_line(vm, ConsoleLevel::Log, &line, false);
        }
        CONSOLE_ASSERT_TAG => {
            let cond = args.first().copied().unwrap_or(Value::FALSE);
            if !unsafe { crate::string::value_to_bool(vm.heap.cage_base(), cond) } {
                let rest = if args.len() > 1 { &args[1..] } else { &[] };
                let msg = if rest.is_empty() {
                    "Assertion failed".to_owned()
                } else {
                    let body = format_console_args(vm, rest, &InspectFormatOptions::console());
                    format!("Assertion failed: {body}")
                };
                emit_console_line(vm, ConsoleLevel::Error, &msg, false);
            }
        }
        CONSOLE_TIME_TAG => {
            let label = label_from_arg(vm, args);
            let now = vm.perf_now_ms();
            if vm.console_state.timers.contains_key(&label) {
                emit_console_line(
                    vm,
                    ConsoleLevel::Warn,
                    &format!("Timer '{label}' already exists"),
                    false,
                );
            } else if vm.console_state.timers.len() < MAX_CONSOLE_TIMERS {
                vm.console_state.timers.insert(label, now);
            }
        }
        CONSOLE_TIME_END_TAG => {
            let label = label_from_arg(vm, args);
            let now = vm.perf_now_ms();
            if let Some(start) = vm.console_state.timers.remove(&label) {
                let elapsed = (now - start).max(0.0);
                emit_console_line(
                    vm,
                    ConsoleLevel::Log,
                    &format!("{label}: {elapsed:.3}ms"),
                    false,
                );
            } else {
                emit_console_line(
                    vm,
                    ConsoleLevel::Warn,
                    &format!("Timer '{label}' does not exist"),
                    false,
                );
            }
        }
        CONSOLE_TIME_LOG_TAG => {
            let label = label_from_arg(vm, args);
            let now = vm.perf_now_ms();
            if let Some(&start) = vm.console_state.timers.get(&label) {
                let elapsed = (now - start).max(0.0);
                let line = if args.len() > 1 {
                    let extra = format_console_args(vm, &args[1..], &InspectFormatOptions::console());
                    format!("{label}: {elapsed:.3}ms {extra}")
                } else {
                    format!("{label}: {elapsed:.3}ms")
                };
                emit_console_line(vm, ConsoleLevel::Log, &line, false);
            } else {
                emit_console_line(
                    vm,
                    ConsoleLevel::Warn,
                    &format!("Timer '{label}' does not exist"),
                    false,
                );
            }
        }
        CONSOLE_TRACE_TAG => {
            let msg = if args.is_empty() {
                String::new()
            } else {
                format_console_args(vm, args, &InspectFormatOptions::console())
            };
            let trace = format_stack_trace(vm, "Trace", &msg, None);
            emit_console_line(vm, ConsoleLevel::Log, &trace, false);
        }
        CONSOLE_COUNT_TAG => {
            let label = label_from_arg(vm, args);
            let count = if let Some(c) = vm.console_state.counters.get_mut(&label) {
                *c = c.saturating_add(1);
                *c
            } else if vm.console_state.counters.len() < MAX_CONSOLE_COUNTERS {
                vm.console_state.counters.insert(label.clone(), 1);
                1
            } else {
                1
            };
            emit_console_line(vm, ConsoleLevel::Log, &format!("{label}: {count}"), false);
        }
        CONSOLE_COUNT_RESET_TAG => {
            let label = label_from_arg(vm, args);
            if vm.console_state.counters.remove(&label).is_none() {
                emit_console_line(
                    vm,
                    ConsoleLevel::Warn,
                    &format!("Count for '{label}' does not exist"),
                    false,
                );
            }
        }
        _ => {
            let line = format_console_args(vm, args, &InspectFormatOptions::console());
            emit_console_line(vm, ConsoleLevel::Log, &line, false);
        }
    }
    Ok(Value::UNDEFINED)
}

fn format_console_table(vm: &Vm, val: Value) -> String {
    let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) else {
        return format_inspect(vm, val, &InspectFormatOptions::console());
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Array) {
        return format_inspect(vm, val, &InspectFormatOptions::default());
    }
    let len = array_len(vm, ptr);
    let show = len.min(32);
    if show == 0 {
        return "(empty table)".to_owned();
    }
    let mut cols: Vec<String> = Vec::new();
    let mut rows: Vec<(String, Vec<(String, String)>)> = Vec::with_capacity(show);
    let cell_opts = InspectFormatOptions {
        max_depth: 1,
        max_bytes: 256,
        max_array_items: 8,
        max_object_keys: 8,
        max_string_len: 64,
        ..InspectFormatOptions::default()
    };
    for i in 0..show {
        let elem = array_get(vm, ptr, i);
        let mut cells = Vec::new();
        if let Some(ep) = elem.as_ptr().filter(|_| elem.is_object()) {
            let ehdr = unsafe { *(vm.heap.ptr_to_raw(ep) as *const CellHeader) };
            if ehdr.kind() == Some(CellKind::Object) {
                let sh = unsafe { (*(vm.heap.ptr_to_raw(ep) as *const ObjectCell)).header.extra };
                for (atom, desc) in vm.shapes.own_keys_in_order(sh).into_iter().take(256) {
                    if (desc.attrs & PROP_ENUMERABLE) == 0 || (atom as usize) >= vm.roots.atoms.cells.len() {
                        continue;
                    }
                    if vm.roots.atoms.is_hidden_atom(atom) {
                        continue;
                    }
                    let k_ref = vm.roots.atoms.get_str(atom);
                    if k_ref.len() > 64 {
                        continue;
                    }
                    let existing = cols.iter().any(|c| c == k_ref);
                    if !existing {
                        if cols.len() >= 12 {
                            continue;
                        }
                        cols.push(k_ref.to_owned());
                    }
                    let fv = format_inspect(vm, read_own_slot(vm, ep, desc.slot), &cell_opts);
                    cells.push((k_ref.to_owned(), fv));
                }
            } else {
                if !cols.iter().any(|c| c == "Values") {
                    cols.push("Values".to_owned());
                }
                cells.push(("Values".to_owned(), format_inspect(vm, elem, &cell_opts)));
            }
        } else {
            if !cols.iter().any(|c| c == "Values") {
                cols.push("Values".to_owned());
            }
            cells.push(("Values".to_owned(), format_inspect(vm, elem, &cell_opts)));
        }
        rows.push((i.to_string(), cells));
    }
    let mut out = format!("| (index) | {} |", cols.join(" | "));
    for (idx, cells) in rows {
        let vals: Vec<String> = cols
            .iter()
            .map(|c| {
                cells
                    .iter()
                    .find(|(k, _)| k == c)
                    .map(|(_, v)| v.clone())
                    .unwrap_or_default()
            })
            .collect();
        out.push_str(&format!("\n| {idx} | {} |", vals.join(" | ")));
    }
    if len > show {
        out.push_str(&format!("\n... {} more rows", len - show));
    }
    out
}
