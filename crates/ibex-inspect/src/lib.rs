//! Opt-in observability crate for `ibex3` (unlinked in default release/iOS builds):
//! - Dual-mode wall-clock CPU (`.cpuprofile`) and deterministic fuel (`.folded`) profiler
//! - GC-derived streaming Chrome DevTools `.heapsnapshot` exporter
//!
//! @ref LLP 0005.004#settled-design-post-panel — opt-in ibex-inspect crate

pub mod heap_snapshot;
mod json_util;
pub mod profiler;

pub use heap_snapshot::{
    HeapSnapshotOptions, HeapSnapshotStats, write_heap_snapshot, write_heap_snapshot_with_options,
};
pub use profiler::{Profiler, ProfilerConfig};
