//! GC-derived streaming Chrome DevTools `.heapsnapshot` exporter.
//!
//! Drives graph construction directly through [`Vm::visit_heap_graph`] (`VmRoots::visit_roots` +
//! `Heap::scan_cell_pointers`), overlaying real JS property names from `ShapeTable`, marking
//! `FLAG_WEAK_ENTRIES` edges as `"weak"`, emitting V8-style strong `key -> value` ephemeron edges,
//! modeling every `ExternalPayload` as a distinct `"native"` node (zero double-counting), and
//! streaming JSON directly to `impl std::io::Write`.
//!
//! @ref LLP 0005.004#3-gc-derived-streaming-heapsnapshot-exporter-cratesibex-inspectsrcheap_snapshotrs — streaming Chrome .heapsnapshot exporter

use crate::json_util::write_json_str;
use ibex_vm::inspect_hooks::{
    HeapEdgeKind, HeapEdgeLabel, HeapGraphVisitor, HeapNodeInfo, HeapNodeKind, HeapNodeRef,
    RootCategory,
};
use ibex_vm::{Vm, VmError};
use std::collections::HashMap;
use std::io::{self, BufWriter, Write};

/// Number of integer fields per node in the Chrome DevTools `.heapsnapshot` `nodes` array.
pub const NODE_FIELDS_LEN: usize = 7;
/// Number of integer fields per edge in the Chrome DevTools `.heapsnapshot` `edges` array.
pub const EDGE_FIELDS_LEN: usize = 3;

/// Options controlling `.heapsnapshot` generation.
#[derive(Copy, Clone, Debug)]
pub struct HeapSnapshotOptions {
    /// Run a compacting `collect_major()` before exporting (default: `true`).
    ///
    /// Note: When `true`, this is a **compacting** snapshot (unreachable garbage is reclaimed
    /// first so `for_each_live_cell` covers the exact post-GC live set). Set to `false` to inspect
    /// the current reachable heap graph without triggering GC.
    pub collect_first: bool,
}

impl Default for HeapSnapshotOptions {
    fn default() -> Self {
        Self {
            collect_first: true,
        }
    }
}

/// Summary statistics returned after streaming a `.heapsnapshot`.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct HeapSnapshotStats {
    pub node_count: usize,
    pub edge_count: usize,
    pub string_count: usize,
    pub total_self_bytes: usize,
}

/// Export a compacting (`collect_first: true`) Chrome DevTools `.heapsnapshot` directly to `writer`.
pub fn write_heap_snapshot(
    vm: &mut Vm,
    writer: &mut impl Write,
) -> Result<HeapSnapshotStats, VmError> {
    write_heap_snapshot_with_options(vm, &HeapSnapshotOptions::default(), writer)
}

/// Export a Chrome DevTools `.heapsnapshot` with explicit [`HeapSnapshotOptions`] directly to `writer`.
pub fn write_heap_snapshot_with_options(
    vm: &mut Vm,
    opts: &HeapSnapshotOptions,
    writer: &mut impl Write,
) -> Result<HeapSnapshotStats, VmError> {
    let mut builder = SnapshotBuilder::new();
    vm.visit_heap_graph(opts.collect_first, &mut builder)?;
    builder
        .stream_json(writer)
        .map_err(|e| VmError::Internal(format!("failed to write heap snapshot: {e}")))
}

struct NodeRecord {
    kind: u32,
    name_str_idx: u32,
    id: u64,
    self_size: usize,
}

#[derive(Copy, Clone)]
struct EncodedEdge {
    kind: u32,
    name_or_index: u32,
    to_node_idx: usize,
}

/// Stable, non-colliding positive node ID derived from node identity (V8 odd/even scheme):
/// - Synthetic root `(root)` = `1`
/// - Synthetic `(GC roots)` = `3`
/// - Synthetic root category `cat` = `5 + 2 * (cat as u64)` (5..=25)
/// - `HostArena` = `27`
/// - In-cage cell `ptr` = `((ptr.0 as u64) + 1024) * 2 + 1` (odd >= 2049)
/// - `ExternalPayload#ext_id` = `((ext_id as u64) + 1) * 2` (even >= 2, disjoint from all odd IDs)
fn stable_node_id(node_ref: HeapNodeRef) -> u64 {
    match node_ref {
        HeapNodeRef::Cell(ptr) => ((ptr.raw() as u64) + 1024) * 2 + 1,
        HeapNodeRef::External(ext_id) => ((ext_id as u64) + 1) * 2,
        HeapNodeRef::HostArena => 27,
    }
}

struct SnapshotBuilder {
    strings: Vec<String>,
    string_map: HashMap<String, u32>,
    nodes: Vec<NodeRecord>,
    edges_by_node: Vec<Vec<EncodedEdge>>,
    node_map: HashMap<HeapNodeRef, usize>,
    root_cat_nodes: HashMap<RootCategory, usize>,
    gc_roots_idx: usize,
    user_root_added: bool,
}

impl SnapshotBuilder {
    fn new() -> Self {
        let mut b = Self {
            strings: Vec::with_capacity(256),
            string_map: HashMap::with_capacity(256),
            nodes: Vec::with_capacity(512),
            edges_by_node: Vec::with_capacity(512),
            node_map: HashMap::with_capacity(512),
            root_cat_nodes: HashMap::with_capacity(12),
            gc_roots_idx: 1,
            user_root_added: false,
        };
        // String index 0 is conventionally empty string "".
        let empty_idx = b.intern_str("");
        // Node 0: V8 synthetic root (holds `(GC roots)` at edge 0 and user-root `globalThis` at edge 1
        // so Chrome DevTools computes real retainer distances instead of "–").
        b.push_node(HeapNodeKind::Synthetic as u32, empty_idx, 1, 0);
        // Node 1: `(GC roots)` synthetic container.
        let gc_roots_name = b.intern_str("(GC roots)");
        let gc_roots_idx = b.push_node(HeapNodeKind::Synthetic as u32, gc_roots_name, 3, 0);
        b.gc_roots_idx = gc_roots_idx;
        b.edges_by_node[0].push(EncodedEdge {
            kind: HeapEdgeKind::Element as u32,
            name_or_index: 0,
            to_node_idx: gc_roots_idx,
        });
        b
    }

    fn intern_str(&mut self, s: &str) -> u32 {
        if let Some(&idx) = self.string_map.get(s) {
            return idx;
        }
        let idx = self.strings.len() as u32;
        self.strings.push(s.to_owned());
        self.string_map.insert(s.to_owned(), idx);
        idx
    }

    fn push_node(&mut self, kind: u32, name_str_idx: u32, id: u64, self_size: usize) -> usize {
        let idx = self.nodes.len();
        self.nodes.push(NodeRecord {
            kind,
            name_str_idx,
            id,
            self_size,
        });
        self.edges_by_node.push(Vec::new());
        idx
    }

    fn root_category_node(&mut self, cat: RootCategory) -> usize {
        if let Some(&idx) = self.root_cat_nodes.get(&cat) {
            return idx;
        }
        let label = match cat {
            RootCategory::Globals => "(Globals)",
            RootCategory::HostRoots => "(Host roots)",
            RootCategory::Stack => "(Stack)",
            RootCategory::Handles => "(Handles)",
            RootCategory::Intrinsics => "(Intrinsics)",
            RootCategory::Atoms => "(Atoms)",
            RootCategory::ModuleStrings => "(Module strings)",
            RootCategory::Templates => "(Templates)",
            RootCategory::Microtasks => "(Microtasks)",
            RootCategory::Other => "(Other roots)",
        };
        let name_idx = self.intern_str(label);
        let id = 5 + 2 * (cat as u64);
        let cat_idx = self.push_node(HeapNodeKind::Synthetic as u32, name_idx, id, 0);
        let edge_idx = self.edges_by_node[self.gc_roots_idx].len() as u32;
        self.edges_by_node[self.gc_roots_idx].push(EncodedEdge {
            kind: HeapEdgeKind::Element as u32,
            name_or_index: edge_idx,
            to_node_idx: cat_idx,
        });
        self.root_cat_nodes.insert(cat, cat_idx);
        cat_idx
    }

    fn encode_edge(&mut self, kind: HeapEdgeKind, label: HeapEdgeLabel<'_>, to_node_idx: usize) -> EncodedEdge {
        match (kind, label) {
            (HeapEdgeKind::Element | HeapEdgeKind::Hidden, HeapEdgeLabel::Index(i)) => {
                EncodedEdge {
                    kind: kind as u32,
                    name_or_index: i,
                    to_node_idx,
                }
            }
            (HeapEdgeKind::Element, HeapEdgeLabel::Name(s)) => EncodedEdge {
                kind: HeapEdgeKind::Internal as u32,
                name_or_index: self.intern_str(s),
                to_node_idx,
            },
            (HeapEdgeKind::Element, HeapEdgeLabel::Owned(s)) => EncodedEdge {
                kind: HeapEdgeKind::Internal as u32,
                name_or_index: self.intern_str(&s),
                to_node_idx,
            },
            (other, HeapEdgeLabel::Name(s)) => EncodedEdge {
                kind: other as u32,
                name_or_index: self.intern_str(s),
                to_node_idx,
            },
            (other, HeapEdgeLabel::Owned(s)) => EncodedEdge {
                kind: other as u32,
                name_or_index: self.intern_str(&s),
                to_node_idx,
            },
            (other, HeapEdgeLabel::Index(i)) => {
                let s = i.to_string();
                EncodedEdge {
                    kind: other as u32,
                    name_or_index: self.intern_str(&s),
                    to_node_idx,
                }
            }
        }
    }

    fn stream_json(&self, writer: &mut impl Write) -> io::Result<HeapSnapshotStats> {
        let mut w = BufWriter::new(writer);
        let node_count = self.nodes.len();
        let edge_count: usize = self.edges_by_node.iter().map(|v| v.len()).sum();
        let total_self_bytes: usize = self.nodes.iter().map(|n| n.self_size).sum();

        w.write_all(
            br#"{"snapshot":{"meta":{"node_fields":["type","name","id","self_size","edge_count","trace_node_id","detachedness"],"node_types":[["hidden","array","string","object","code","closure","regexp","number","native","synthetic","concatenated string","sliced string","symbol","bigint"],"string","number","number","number","number","number"],"edge_fields":["type","name_or_index","to_node"],"edge_types":[["context","element","property","internal","hidden","shortcut","weak"],"string_or_number","node"],"trace_function_info_fields":["function_id","name","script_name","script_id","line","column"],"trace_node_fields":["id","function_info_index","count","size","children"],"sample_fields":["timestamp_us","last_assigned_id"],"location_fields":["object_index","script_id","line","column"]},"node_count":"#,
        )?;
        write!(
            w,
            "{node_count},\"edge_count\":{edge_count},\"trace_function_count\":0}},\"nodes\":["
        )?;

        for (idx, node) in self.nodes.iter().enumerate() {
            if idx > 0 {
                w.write_all(b",")?;
            }
            let ec = self.edges_by_node[idx].len();
            write!(
                w,
                "{},{},{},{},{},0,0",
                node.kind, node.name_str_idx, node.id, node.self_size, ec
            )?;
        }

        w.write_all(b"],\"edges\":[")?;
        let mut first_edge = true;
        for edges in &self.edges_by_node {
            for e in edges {
                if !first_edge {
                    w.write_all(b",")?;
                }
                first_edge = false;
                let to_node_offset = e.to_node_idx * NODE_FIELDS_LEN;
                write!(w, "{},{},{}", e.kind, e.name_or_index, to_node_offset)?;
            }
        }

        w.write_all(
            b"],\"trace_function_infos\":[],\"trace_tree\":[],\"samples\":[],\"locations\":[],\"strings\":[",
        )?;
        for (idx, s) in self.strings.iter().enumerate() {
            if idx > 0 {
                w.write_all(b",")?;
            }
            write_json_str(&mut w, s)?;
        }
        w.write_all(b"]}")?;
        w.flush()?;

        Ok(HeapSnapshotStats {
            node_count,
            edge_count,
            string_count: self.strings.len(),
            total_self_bytes,
        })
    }
}

impl HeapGraphVisitor for SnapshotBuilder {
    fn on_node(&mut self, info: HeapNodeInfo) {
        if self.node_map.contains_key(&info.node_ref) {
            return;
        }
        let name_idx = self.intern_str(&info.name);
        let id = stable_node_id(info.node_ref);
        let idx = self.push_node(info.kind as u32, name_idx, id, info.self_size);
        self.node_map.insert(info.node_ref, idx);
    }

    fn on_root_edge(&mut self, category: RootCategory, label: HeapEdgeLabel<'_>, target: HeapNodeRef) {
        let Some(&to_idx) = self.node_map.get(&target) else {
            return;
        };
        // V8 convention: attach `globalThis` as a direct user-root child of node 0 so DevTools
        // computes real retainer distances (distance 1 for `globalThis`) instead of "–".
        if category == RootCategory::Globals && !self.user_root_added {
            self.user_root_added = true;
            let root_edge_idx = self.edges_by_node[0].len() as u32;
            self.edges_by_node[0].push(EncodedEdge {
                kind: HeapEdgeKind::Element as u32,
                name_or_index: root_edge_idx,
                to_node_idx: to_idx,
            });
        }
        let cat_idx = self.root_category_node(category);
        let edge = self.encode_edge(HeapEdgeKind::Internal, label, to_idx);
        self.edges_by_node[cat_idx].push(edge);
    }

    fn on_edge(
        &mut self,
        from: HeapNodeRef,
        kind: HeapEdgeKind,
        label: HeapEdgeLabel<'_>,
        to: HeapNodeRef,
    ) {
        let (Some(&from_idx), Some(&to_idx)) = (self.node_map.get(&from), self.node_map.get(&to))
        else {
            return;
        };
        let edge = self.encode_edge(kind, label, to_idx);
        self.edges_by_node[from_idx].push(edge);
    }
}
