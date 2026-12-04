//! Opt-in zero-Rust-glue JS <-> Swift 6 / Kotlin native module ABI, positional `IBW1` wire
//! codec, closable cross-thread inbox, VM runtime host, and multi-target AOT codegen (`LLP 0011`).
//!
//! Bare `ibex-vm` and `ibex-cli` never depend on this crate (0 bytes when unused).
//!
//! @ref LLP 0011#layer-a--ibex3cratesibex-native-abi-opt-in-mechanism-0-bytes-in-bare-ibex-vm — ibex-native-abi crate root

pub mod c_abi;
pub mod codegen;
mod helpers;
pub mod inbox;
pub mod runtime;
pub mod schema;
pub mod wire;

pub use c_abi::{
    IbexCallContextC, IbexHandleC, IbexNativeInbox, IbexNativeVTable, IbexWireOut, IbexWireSliceC,
    MarshaledWireSlice, NativeModuleBinding, wire_slice_to_owned,
};
pub use codegen::{
    GeneratedArtifact, generate_kotlin_bridge, generate_swift6_bridge, generate_ts_dts,
};
pub use inbox::{IbexAsyncTokenC, NativeInbound, NativeInbox};
pub use runtime::{NativeCallDecision, NativeHostHooks, NativeModuleHost};
pub use schema::{
    CallOrigin, ClassDecl, EnumDecl, EventDecl, ExecutionAffinity, FieldDecl,
    IBEX_NATIVE_ABI_VERSION, NativeModuleSchema, NativeType, OpDecl, OverflowPolicy, RecordDecl,
};
pub use wire::{
    HandleCodec, WireAttachments, WireError, WirePayload, WireReader, WireWriter,
    decode_wire_to_js, encode_js_value, js_buffer_to_shared_bytes,
};
