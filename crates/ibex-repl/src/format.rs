//! Cycle-safe, side-effect-free, ANSI-colorized JavaScript value pretty-printer for the REPL,
//! delegating to the shared `ibex_vm::inspect_fmt` engine.
//!
//! @ref LLP 0014.000#24-shared-cycle-safe-formatter-inspect_fmtrs-shapetable-type-sketches--complete-console — shared REPL formatter

use ibex_value::Value;
use ibex_vm::Vm;
use ibex_vm::inspect_fmt::{InspectFormatOptions, format_inspect, read_data_prop_inert};

const RESET: &str = "\x1b[0m";
const RED: &str = "\x1b[31m";

/// Format a JS `Value` for REPL display (Node/Bun-inspired, side-effect-free, cycle-safe).
pub fn format_repl_value(vm: &mut Vm, val: Value, color: bool) -> String {
    format_inspect(vm, val, &InspectFormatOptions::repl(color))
}

/// Format a thrown JS exception or Promise rejection for REPL output.
pub fn format_repl_error(vm: &mut Vm, exc: Value, color: bool) -> String {
    let report = vm.inspect_thrown(exc);
    let rendered = report.format_with_stack();
    if color {
        format!("{RED}{rendered}{RESET}")
    } else {
        rendered
    }
}

/// Side-effect-free data-property lookup along the prototype chain (never invokes getters).
pub(crate) fn read_data_prop_on_chain(vm: &Vm, cur: Value, atom: u32) -> Option<Value> {
    read_data_prop_inert(vm, cur, atom)
}
