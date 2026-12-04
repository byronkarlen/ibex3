//! Multi-target Schema-First AOT codegen emitting strict Swift 6, Kotlin (JVM/Android JNI),
//! and TypeScript `.d.ts` bindings directly from a [`NativeModuleSchema`] (`LLP 0011`).
//!
//! Zero Rust glue required by module authors! Every generated artifact embeds the canonical
//! `schema_hash` and `IBEX_NATIVE_ABI_VERSION` for fail-closed load-time verification.
//!
//! @ref LLP 0011#layer-a--ibex3cratesibex-native-abi-opt-in-mechanism-0-bytes-in-bare-ibex-vm — Swift 6, Kotlin & TS codegen

use crate::schema::{
    ClassDecl, ExecutionAffinity, IBEX_NATIVE_ABI_VERSION, NativeModuleSchema, NativeType, OpDecl,
};
use std::fmt::Write as _;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GeneratedArtifact {
    pub filename: String,
    pub content: String,
}

fn pascal_case(s: &str) -> String {
    let mut out = String::new();
    let mut cap = true;
    for ch in s.chars() {
        if ch == '-' || ch == '_' || ch == '.' || ch == '/' || ch == ' ' {
            cap = true;
        } else if cap {
            for u in ch.to_uppercase() {
                out.push(u);
            }
            cap = false;
        } else {
            out.push(ch);
        }
    }
    if out.is_empty() {
        out.push_str("Module");
    }
    out
}

fn camel_case(s: &str) -> String {
    let p = pascal_case(s);
    let mut chars = p.chars();
    match chars.next() {
        None => String::new(),
        Some(first) => first.to_lowercase().collect::<String>() + chars.as_str(),
    }
}

fn sanitize_c_ident(s: &str) -> String {
    s.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

// ===========================================================================
// 1. Swift 6 AOT Codegen (`-swift-version 6`, `Sendable`, `@_cdecl`, zero Obj-C++)
// ===========================================================================

fn swift_type(ty: &NativeType) -> String {
    match ty {
        NativeType::Unit => "Void".into(),
        NativeType::Bool => "Bool".into(),
        NativeType::I32 => "Int32".into(),
        NativeType::I64 => "Int64".into(),
        NativeType::F64 => "Double".into(),
        NativeType::String => "String".into(),
        NativeType::Bytes => "IbexBytes".into(),
        NativeType::Slab => "IbexOpaqueSlab".into(),
        NativeType::Frame => "IbexOpaqueFrame".into(),
        NativeType::Handle(c) => format!("{c}Handle"),
        NativeType::Enum(e) => e.clone(),
        NativeType::Record(r) => r.clone(),
        NativeType::Option(inner) => format!("{}?", swift_type(inner)),
        NativeType::Array(inner) => format!("[{}]", swift_type(inner)),
        NativeType::Dynamic => "IbexDynamicValue".into(),
    }
}

fn emit_swift_decode(out: &mut String, indent: &str, ty: &NativeType, var: &str, r_var: &str) {
    match ty {
        NativeType::Unit => {
            let _ = writeln!(out, "{indent}let {var}: Void = ()");
        }
        NativeType::Bool => {
            let _ = writeln!(out, "{indent}let {var} = try {r_var}.readBool()");
        }
        NativeType::I32 => {
            let _ = writeln!(out, "{indent}let {var} = try {r_var}.readI32()");
        }
        NativeType::I64 => {
            let _ = writeln!(out, "{indent}let {var} = try {r_var}.readI64()");
        }
        NativeType::F64 => {
            let _ = writeln!(out, "{indent}let {var} = try {r_var}.readF64()");
        }
        NativeType::String => {
            let _ = writeln!(out, "{indent}let {var} = try {r_var}.readString()");
        }
        NativeType::Bytes => {
            let _ = writeln!(out, "{indent}let {var} = try {r_var}.readBytes()");
        }
        NativeType::Slab => {
            let _ = writeln!(out, "{indent}let {var} = try {r_var}.readSlab()");
        }
        NativeType::Frame => {
            let _ = writeln!(out, "{indent}let {var} = try {r_var}.readFrame()");
        }
        NativeType::Handle(c) => {
            let _ = writeln!(out, "{indent}let {var} = {c}Handle(raw: try {r_var}.readHandle())");
        }
        NativeType::Enum(e) => {
            let _ = writeln!(out, "{indent}let {var} = try {e}.decode(from: &{r_var})");
        }
        NativeType::Record(r) => {
            let _ = writeln!(out, "{indent}let {var} = try {r}.decode(from: &{r_var})");
        }
        NativeType::Option(inner) => {
            let st = swift_type(inner);
            let _ = writeln!(out, "{indent}let {var}: {st}? = try {r_var}.readOption {{ _r in");
            emit_swift_decode(out, &format!("{indent}    "), inner, "_optVal", "_r");
            let _ = writeln!(out, "{indent}    return _optVal");
            let _ = writeln!(out, "{indent}}}");
        }
        NativeType::Array(inner) => {
            let st = swift_type(inner);
            let _ = writeln!(out, "{indent}let {var}: [{st}] = try {r_var}.readArray {{ _r in");
            emit_swift_decode(out, &format!("{indent}    "), inner, "_elem", "_r");
            let _ = writeln!(out, "{indent}    return _elem");
            let _ = writeln!(out, "{indent}}}");
        }
        NativeType::Dynamic => {
            let _ = writeln!(out, "{indent}let {var} = try {r_var}.readDynamic()");
        }
    }
}

fn emit_swift_encode(out: &mut String, indent: &str, ty: &NativeType, expr: &str) {
    match ty {
        NativeType::Unit => {}
        NativeType::Bool => {
            let _ = writeln!(out, "{indent}writer.writeBool({expr})");
        }
        NativeType::I32 => {
            let _ = writeln!(out, "{indent}writer.writeI32({expr})");
        }
        NativeType::I64 => {
            let _ = writeln!(out, "{indent}writer.writeI64({expr})");
        }
        NativeType::F64 => {
            let _ = writeln!(out, "{indent}writer.writeF64({expr})");
        }
        NativeType::String => {
            let _ = writeln!(out, "{indent}writer.writeString({expr})");
        }
        NativeType::Bytes => {
            let _ = writeln!(out, "{indent}writer.writeBytes({expr})");
        }
        NativeType::Slab => {
            let _ = writeln!(out, "{indent}writer.writeSlab({expr})");
        }
        NativeType::Frame => {
            let _ = writeln!(out, "{indent}writer.writeFrame({expr})");
        }
        NativeType::Handle(_) => {
            let _ = writeln!(out, "{indent}writer.writeHandle({expr}.raw)");
        }
        NativeType::Enum(_) | NativeType::Record(_) => {
            let _ = writeln!(out, "{indent}{expr}.encode(to: &writer)");
        }
        NativeType::Option(inner) => {
            let _ = writeln!(out, "{indent}if let _v = {expr} {{");
            let _ = writeln!(out, "{indent}    writer.writeU8(1)");
            emit_swift_encode(out, &format!("{indent}    "), inner, "_v");
            let _ = writeln!(out, "{indent}}} else {{");
            let _ = writeln!(out, "{indent}    writer.writeU8(0)");
            let _ = writeln!(out, "{indent}}}");
        }
        NativeType::Array(inner) => {
            let _ = writeln!(out, "{indent}writer.writeU32(UInt32({expr}.count))");
            let _ = writeln!(out, "{indent}for _item in {expr} {{");
            emit_swift_encode(out, &format!("{indent}    "), inner, "_item");
            let _ = writeln!(out, "{indent}}}");
        }
        NativeType::Dynamic => {
            let _ = writeln!(out, "{indent}writer.writeDynamic({expr})");
        }
    }
}

/// Generate a strict Swift 6 (`Sendable`, `@_cdecl`, zero `[String: Any]`, zero Obj-C++)
/// module bridge file from `schema`.
pub fn generate_swift6_bridge(schema: &NativeModuleSchema) -> Result<GeneratedArtifact, String> {
    schema.validate()?;
    let hash = schema.schema_hash();
    let pascal = pascal_case(&schema.module_name);
    let c_sym = sanitize_c_ident(&schema.module_name);
    let mut out = String::with_capacity(8192);

    let _ = writeln!(out, "// GENERATED BY ibex-native-abi (LLP 0011) — DO NOT EDIT");
    let _ = writeln!(out, "// Swift 6 strict concurrency (-swift-version 6), zero Obj-C++, strictly typed Sendable.");
    let _ = writeln!(out, "import Foundation");
    let _ = writeln!(out, "import IbexNativeABI\n");

    let _ = writeln!(out, "public enum {pascal}SchemaInfo {{");
    let _ = writeln!(out, "    public static let abiVersion: UInt32 = {IBEX_NATIVE_ABI_VERSION}");
    let _ = writeln!(out, "    public static let moduleName: String = {:?}", schema.module_name);
    let _ = writeln!(out, "    public static let schemaHash: UInt64 = 0x{hash:016x}");
    let _ = writeln!(out, "}}\n");

    // Enums
    for e in &schema.enums {
        let _ = writeln!(out, "public enum {}: UInt16, Sendable, Equatable {{", e.name);
        for (i, v) in e.variants.iter().enumerate() {
            let _ = writeln!(out, "    case {} = {i}", camel_case(v));
        }
        let _ = writeln!(out, "    static func decode(from reader: inout IbexWireReader) throws -> Self {{");
        let _ = writeln!(out, "        let raw = try reader.readU16()");
        let _ = writeln!(out, "        guard let v = Self(rawValue: raw) else {{ throw IbexWireError.invalidEnum(raw) }}");
        let _ = writeln!(out, "        return v");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "    func encode(to writer: inout IbexWireWriter) {{ writer.writeU16(self.rawValue) }}");
        let _ = writeln!(out, "}}\n");
    }

    // Records
    for r in &schema.records {
        let _ = writeln!(out, "public struct {}: Sendable, Equatable {{", r.name);
        for f in &r.fields {
            let _ = writeln!(out, "    public let {}: {}", f.name, swift_type(&f.ty));
        }
        let init_params: Vec<String> = r
            .fields
            .iter()
            .map(|f| format!("{}: {}", f.name, swift_type(&f.ty)))
            .collect();
        let _ = writeln!(out, "    public init({}) {{", init_params.join(", "));
        for f in &r.fields {
            let _ = writeln!(out, "        self.{} = {}", f.name, f.name);
        }
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "    static func decode(from reader: inout IbexWireReader) throws -> Self {{");
        for f in &r.fields {
            emit_swift_decode(&mut out, "        ", &f.ty, &format!("f_{}", f.name), "reader");
        }
        let args: Vec<String> = r
            .fields
            .iter()
            .map(|f| format!("{}: f_{}", f.name, f.name))
            .collect();
        let _ = writeln!(out, "        return Self({})", args.join(", "));
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "    func encode(to writer: inout IbexWireWriter) {{");
        for f in &r.fields {
            emit_swift_encode(&mut out, "        ", &f.ty, &format!("self.{}", f.name));
        }
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "}}\n");
    }

    // Typed Native Handle wrappers
    for cls in &schema.classes {
        let _ = writeln!(
            out,
            "public struct {}Handle: Sendable, Hashable {{ public let raw: IbexHandleC; public init(raw: IbexHandleC) {{ self.raw = raw }} }}\n",
            cls.name
        );
    }

    // Author Protocol
    let _ = writeln!(out, "/// Implement this protocol in pure Swift 6 — zero Rust glue required.");
    let _ = writeln!(out, "public protocol {pascal}Module: Sendable {{");
    for op in &schema.ops {
        let params: Vec<String> = op
            .params
            .iter()
            .map(|p| format!("{}: {}", p.name, swift_type(&p.ty)))
            .collect();
        let sig_params = if params.is_empty() {
            "ctx: IbexCallContextC".to_owned()
        } else {
            format!("ctx: IbexCallContextC, {}", params.join(", "))
        };
        let async_kw = if op.is_async { "async " } else { "" };
        let main_attr = if op.affinity == ExecutionAffinity::Main {
            "@MainActor "
        } else {
            ""
        };
        let ret_s = if op.ret == NativeType::Unit {
            String::new()
        } else {
            format!(" -> {}", swift_type(&op.ret))
        };
        let _ = writeln!(
            out,
            "    {main_attr}func {}({sig_params}) {async_kw}throws{ret_s}",
            op.name
        );
    }
    for cls in &schema.classes {
        let _ = writeln!(out, "    func destroy{}(_ handle: {}Handle)", cls.name, cls.name);
    }
    for ev in &schema.events {
        let _ = writeln!(
            out,
            "    func setObserving{}(_ active: Bool)",
            pascal_case(&ev.name)
        );
    }
    let _ = writeln!(out, "}}\n");

    // Static Adapter + C-ABI VTable entry points
    let _ = writeln!(out, "public final class {pascal}SwiftAdapter: @unchecked Sendable {{");
    let _ = writeln!(out, "    private let impl: any {pascal}Module");
    let _ = writeln!(out, "    private let lock = NSLock()");
    let _ = writeln!(out, "    private var tasks: [UInt64: Task<Void, Never>] = [:]");
    let _ = writeln!(out, "    public init(_ impl: any {pascal}Module) {{ self.impl = impl }}\n");

    let _ = writeln!(out, "    public func vtable() -> IbexNativeVTable {{");
    let _ = writeln!(out, "        let ptr = Unmanaged.passRetained(self).toOpaque()");
    let _ = writeln!(out, "        return IbexNativeVTable(");
    let _ = writeln!(out, "            abi_version: {pascal}SchemaInfo.abiVersion,");
    let _ = writeln!(out, "            reserved: 0,");
    let _ = writeln!(out, "            schema_hash: {pascal}SchemaInfo.schemaHash,");
    let _ = writeln!(out, "            module_name_ptr: nil,");
    let _ = writeln!(out, "            module_name_len: 0,");
    let _ = writeln!(out, "            userdata: ptr,");
    let _ = writeln!(out, "            invoke_sync: ibex_{c_sym}_invoke_sync,");
    let _ = writeln!(out, "            invoke_async: ibex_{c_sym}_invoke_async,");
    let _ = writeln!(out, "            cancel_async: ibex_{c_sym}_cancel_async,");
    let _ = writeln!(out, "            destroy_handle: ibex_{c_sym}_destroy_handle,");
    let _ = writeln!(out, "            observe_event: ibex_{c_sym}_observe_event");
    let _ = writeln!(out, "        )");
    let _ = writeln!(out, "    }}\n");

    // Dispatch sync
    let _ = writeln!(
        out,
        "    fileprivate func dispatchSync(opId: UInt16, ctx: IbexCallContextC, slice: IbexWireSliceC, out: OpaquePointer) -> Int32 {{"
    );
    let _ = writeln!(out, "        do {{");
    let _ = writeln!(out, "            var reader = IbexWireReader(slice: slice)");
    let _ = writeln!(out, "            var writer = IbexWireWriter()");
    let _ = writeln!(out, "            switch opId {{");
    for op in schema.ops.iter().filter(|o| !o.is_async) {
        let _ = writeln!(out, "            case {}:", op.op_id);
        for p in &op.params {
            emit_swift_decode(&mut out, "                ", &p.ty, &format!("arg_{}", p.name), "reader");
        }
        let call_args = swift_call_args(op);
        if op.ret == NativeType::Unit {
            let _ = writeln!(out, "                try impl.{}({call_args})", op.name);
        } else {
            let _ = writeln!(out, "                let _res = try impl.{}({call_args})", op.name);
            emit_swift_encode(&mut out, "                ", &op.ret, "_res");
        }
    }
    let _ = writeln!(out, "            default: throw IbexWireError.unknownOp(opId)");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "            writer.flush(into: out)");
    let _ = writeln!(out, "            return 0");
    let _ = writeln!(out, "        }} catch {{");
    let _ = writeln!(out, "            IbexWireWriter.writeError(error, into: out)");
    let _ = writeln!(out, "            return 1");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}\n");

    // Dispatch async
    let _ = writeln!(
        out,
        "    fileprivate func dispatchAsync(opId: UInt16, ctx: IbexCallContextC, token: IbexAsyncTokenC, cancelToken: UInt64, inbox: OpaquePointer, slice: IbexWireSliceC) -> Int32 {{"
    );
    let _ = writeln!(out, "        let ownedInbox = ibex_inbox_retain(inbox)");
    let _ = writeln!(out, "        let ownedSlice = IbexOwnedWireInput(borrowing: slice)");
    let _ = writeln!(out, "        let moduleImpl = self.impl");
    let _ = writeln!(out, "        let task = Task {{ [weak self] in");
    let _ = writeln!(out, "            defer {{ ibex_inbox_release(ownedInbox); self?.removeTask(cancelToken) }}");
    let _ = writeln!(out, "            do {{");
    let _ = writeln!(out, "                var reader = ownedSlice.makeReader()");
    let _ = writeln!(out, "                var writer = IbexWireWriter()");
    let _ = writeln!(out, "                switch opId {{");
    for op in schema.ops.iter().filter(|o| o.is_async) {
        let _ = writeln!(out, "                case {}:", op.op_id);
        for p in &op.params {
            emit_swift_decode(&mut out, "                    ", &p.ty, &format!("arg_{}", p.name), "reader");
        }
        let call_args = swift_call_args(op);
        if op.ret == NativeType::Unit {
            let _ = writeln!(out, "                    try await moduleImpl.{}({call_args})", op.name);
        } else {
            let _ = writeln!(
                out,
                "                    let _res = try await moduleImpl.{}({call_args})",
                op.name
            );
            emit_swift_encode(&mut out, "                    ", &op.ret, "_res");
        }
    }
    let _ = writeln!(out, "                default: throw IbexWireError.unknownOp(opId)");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "                writer.resolveAsync(inbox: ownedInbox, token: token)");
    let _ = writeln!(out, "            }} catch {{");
    let _ = writeln!(out, "                IbexWireWriter.rejectAsync(inbox: ownedInbox, token: token, error: error)");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "        lock.lock(); tasks[cancelToken] = task; lock.unlock()");
    let _ = writeln!(out, "        return 0");
    let _ = writeln!(out, "    }}\n");

    let _ = writeln!(out, "    fileprivate func cancel(cancelToken: UInt64) {{");
    let _ = writeln!(out, "        lock.lock(); let t = tasks.removeValue(forKey: cancelToken); lock.unlock()");
    let _ = writeln!(out, "        t?.cancel()");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    private func removeTask(_ cancelToken: UInt64) {{");
    let _ = writeln!(out, "        lock.lock(); tasks.removeValue(forKey: cancelToken); lock.unlock()");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    fileprivate func destroyHandle(classId: UInt16, handle: IbexHandleC) {{");
    let _ = writeln!(out, "        switch classId {{");
    for cls in &schema.classes {
        let _ = writeln!(
            out,
            "        case {}: impl.destroy{}({}Handle(raw: handle))",
            cls.class_id, cls.name, cls.name
        );
    }
    let _ = writeln!(out, "        default: break");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    fileprivate func observeEvent(eventId: UInt16, active: Bool) {{");
    let _ = writeln!(out, "        switch eventId {{");
    for ev in &schema.events {
        let _ = writeln!(
            out,
            "        case {}: impl.setObserving{}(active)",
            ev.event_id,
            pascal_case(&ev.name)
        );
    }
    let _ = writeln!(out, "        default: break");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}\n");

    // @_cdecl C trampolines
    let _ = writeln!(out, "@_cdecl(\"ibex_{c_sym}_invoke_sync\")");
    let _ = writeln!(out, "public func ibex_{c_sym}_invoke_sync(_ ud: UnsafeMutableRawPointer?, _ opId: UInt16, _ ctx: UnsafePointer<IbexCallContextC>?, _ args: UnsafePointer<IbexWireSliceC>?, _ out: OpaquePointer?) -> Int32 {{");
    let _ = writeln!(out, "    guard let ud, let ctx, let args, let out else {{ return 1 }}");
    let _ = writeln!(out, "    let adapter = Unmanaged<{pascal}SwiftAdapter>.fromOpaque(ud).takeUnretainedValue()");
    let _ = writeln!(out, "    return adapter.dispatchSync(opId: opId, ctx: ctx.pointee, slice: args.pointee, out: out)");
    let _ = writeln!(out, "}}\n");

    let _ = writeln!(out, "@_cdecl(\"ibex_{c_sym}_invoke_async\")");
    let _ = writeln!(out, "public func ibex_{c_sym}_invoke_async(_ ud: UnsafeMutableRawPointer?, _ opId: UInt16, _ ctx: UnsafePointer<IbexCallContextC>?, _ token: IbexAsyncTokenC, _ cancelToken: UInt64, _ inbox: OpaquePointer?, _ args: UnsafePointer<IbexWireSliceC>?) -> Int32 {{");
    let _ = writeln!(out, "    guard let ud, let ctx, let inbox, let args else {{ return 1 }}");
    let _ = writeln!(out, "    let adapter = Unmanaged<{pascal}SwiftAdapter>.fromOpaque(ud).takeUnretainedValue()");
    let _ = writeln!(out, "    return adapter.dispatchAsync(opId: opId, ctx: ctx.pointee, token: token, cancelToken: cancelToken, inbox: inbox, slice: args.pointee)");
    let _ = writeln!(out, "}}\n");

    let _ = writeln!(out, "@_cdecl(\"ibex_{c_sym}_cancel_async\")");
    let _ = writeln!(out, "public func ibex_{c_sym}_cancel_async(_ ud: UnsafeMutableRawPointer?, _ cancelToken: UInt64) {{");
    let _ = writeln!(out, "    guard let ud else {{ return }}");
    let _ = writeln!(out, "    Unmanaged<{pascal}SwiftAdapter>.fromOpaque(ud).takeUnretainedValue().cancel(cancelToken: cancelToken)");
    let _ = writeln!(out, "}}\n");

    let _ = writeln!(out, "@_cdecl(\"ibex_{c_sym}_destroy_handle\")");
    let _ = writeln!(out, "public func ibex_{c_sym}_destroy_handle(_ ud: UnsafeMutableRawPointer?, _ classId: UInt16, _ handle: IbexHandleC) {{");
    let _ = writeln!(out, "    guard let ud else {{ return }}");
    let _ = writeln!(out, "    Unmanaged<{pascal}SwiftAdapter>.fromOpaque(ud).takeUnretainedValue().destroyHandle(classId: classId, handle: handle)");
    let _ = writeln!(out, "}}\n");

    let _ = writeln!(out, "@_cdecl(\"ibex_{c_sym}_observe_event\")");
    let _ = writeln!(out, "public func ibex_{c_sym}_observe_event(_ ud: UnsafeMutableRawPointer?, _ eventId: UInt16, _ active: UInt8) {{");
    let _ = writeln!(out, "    guard let ud else {{ return }}");
    let _ = writeln!(out, "    Unmanaged<{pascal}SwiftAdapter>.fromOpaque(ud).takeUnretainedValue().observeEvent(eventId: eventId, active: active != 0)");
    let _ = writeln!(out, "}}");

    Ok(GeneratedArtifact {
        filename: format!("{pascal}Bridge.swift"),
        content: out,
    })
}

fn swift_call_args(op: &OpDecl) -> String {
    let mut parts = vec!["ctx: ctx".to_owned()];
    for p in &op.params {
        parts.push(format!("{}: arg_{}", p.name, p.name));
    }
    parts.join(", ")
}

// ===========================================================================
// 2. Kotlin AOT Codegen (Pure Kotlin + Generic JNI Dispatcher, zero C++)
// ===========================================================================

fn kotlin_type(ty: &NativeType) -> String {
    match ty {
        NativeType::Unit => "Unit".into(),
        NativeType::Bool => "Boolean".into(),
        NativeType::I32 => "Int".into(),
        NativeType::I64 => "Long".into(),
        NativeType::F64 => "Double".into(),
        NativeType::String => "String".into(),
        NativeType::Bytes => "IbexBytes".into(),
        NativeType::Slab => "IbexSlab".into(),
        NativeType::Frame => "IbexFrame".into(),
        NativeType::Handle(c) => format!("{c}Handle"),
        NativeType::Enum(e) => e.clone(),
        NativeType::Record(r) => r.clone(),
        NativeType::Option(inner) => format!("{}?", kotlin_type(inner)),
        NativeType::Array(inner) => format!("List<{}>", kotlin_type(inner)),
        NativeType::Dynamic => "IbexDynamicValue".into(),
    }
}

fn emit_kotlin_decode(out: &mut String, indent: &str, ty: &NativeType, var: &str) {
    match ty {
        NativeType::Unit => {
            let _ = writeln!(out, "{indent}val {var} = Unit");
        }
        NativeType::Bool => {
            let _ = writeln!(out, "{indent}val {var} = reader.readBool()");
        }
        NativeType::I32 => {
            let _ = writeln!(out, "{indent}val {var} = reader.readI32()");
        }
        NativeType::I64 => {
            let _ = writeln!(out, "{indent}val {var} = reader.readI64()");
        }
        NativeType::F64 => {
            let _ = writeln!(out, "{indent}val {var} = reader.readF64()");
        }
        NativeType::String => {
            let _ = writeln!(out, "{indent}val {var} = reader.readString()");
        }
        NativeType::Bytes => {
            let _ = writeln!(out, "{indent}val {var} = reader.readBytes()");
        }
        NativeType::Slab => {
            let _ = writeln!(out, "{indent}val {var} = reader.readSlab()");
        }
        NativeType::Frame => {
            let _ = writeln!(out, "{indent}val {var} = reader.readFrame()");
        }
        NativeType::Handle(c) => {
            let _ = writeln!(out, "{indent}val {var} = {c}Handle(reader.readHandle())");
        }
        NativeType::Enum(e) => {
            let _ = writeln!(out, "{indent}val {var} = {e}.decode(reader)");
        }
        NativeType::Record(r) => {
            let _ = writeln!(out, "{indent}val {var} = {r}.decode(reader)");
        }
        NativeType::Option(inner) => {
            let _ = writeln!(out, "{indent}val {var} = if (reader.readU8() == 0) null else run {{");
            emit_kotlin_decode(out, &format!("{indent}    "), inner, "_v");
            let _ = writeln!(out, "{indent}    _v");
            let _ = writeln!(out, "{indent}}}");
        }
        NativeType::Array(inner) => {
            let _ = writeln!(out, "{indent}val {var} = List(reader.readU32()) {{");
            emit_kotlin_decode(out, &format!("{indent}    "), inner, "_e");
            let _ = writeln!(out, "{indent}    _e");
            let _ = writeln!(out, "{indent}}}");
        }
        NativeType::Dynamic => {
            let _ = writeln!(out, "{indent}val {var} = reader.readDynamic()");
        }
    }
}

fn emit_kotlin_encode(out: &mut String, indent: &str, ty: &NativeType, expr: &str) {
    match ty {
        NativeType::Unit => {}
        NativeType::Bool => {
            let _ = writeln!(out, "{indent}writer.writeBool({expr})");
        }
        NativeType::I32 => {
            let _ = writeln!(out, "{indent}writer.writeI32({expr})");
        }
        NativeType::I64 => {
            let _ = writeln!(out, "{indent}writer.writeI64({expr})");
        }
        NativeType::F64 => {
            let _ = writeln!(out, "{indent}writer.writeF64({expr})");
        }
        NativeType::String => {
            let _ = writeln!(out, "{indent}writer.writeString({expr})");
        }
        NativeType::Bytes => {
            let _ = writeln!(out, "{indent}writer.writeBytes({expr})");
        }
        NativeType::Slab => {
            let _ = writeln!(out, "{indent}writer.writeSlab({expr})");
        }
        NativeType::Frame => {
            let _ = writeln!(out, "{indent}writer.writeFrame({expr})");
        }
        NativeType::Handle(_) => {
            let _ = writeln!(out, "{indent}writer.writeHandle({expr}.raw)");
        }
        NativeType::Enum(_) | NativeType::Record(_) => {
            let _ = writeln!(out, "{indent}{expr}.encode(writer)");
        }
        NativeType::Option(inner) => {
            let _ = writeln!(out, "{indent}if ({expr} == null) {{ writer.writeU8(0) }} else {{");
            let _ = writeln!(out, "{indent}    writer.writeU8(1)");
            emit_kotlin_encode(out, &format!("{indent}    "), inner, expr);
            let _ = writeln!(out, "{indent}}}");
        }
        NativeType::Array(inner) => {
            let _ = writeln!(out, "{indent}writer.writeU32({expr}.size)");
            let _ = writeln!(out, "{indent}for (_item in {expr}) {{");
            emit_kotlin_encode(out, &format!("{indent}    "), inner, "_item");
            let _ = writeln!(out, "{indent}}}");
        }
        NativeType::Dynamic => {
            let _ = writeln!(out, "{indent}writer.writeDynamic({expr})");
        }
    }
}

/// Generate a pure Kotlin (Android/JVM) module bridge using `AutoCloseable` attachments,
/// `suspend fun` coroutines, and the generic JNI dispatcher (zero C++ glue).
pub fn generate_kotlin_bridge(
    schema: &NativeModuleSchema,
    kotlin_package: &str,
) -> Result<GeneratedArtifact, String> {
    schema.validate()?;
    let hash = schema.schema_hash();
    let pascal = pascal_case(&schema.module_name);
    let mut out = String::with_capacity(8192);

    let _ = writeln!(out, "// GENERATED BY ibex-native-abi (LLP 0011) — DO NOT EDIT");
    let _ = writeln!(out, "package {kotlin_package}\n");
    let _ = writeln!(out, "import dev.ibex.abi.*");
    let _ = writeln!(out, "import kotlinx.coroutines.*");
    let _ = writeln!(out, "import java.util.concurrent.ConcurrentHashMap\n");

    let _ = writeln!(out, "object {pascal}SchemaInfo {{");
    let _ = writeln!(out, "    const val ABI_VERSION: Int = {IBEX_NATIVE_ABI_VERSION}");
    let _ = writeln!(out, "    const val MODULE_NAME: String = {:?}", schema.module_name);
    let _ = writeln!(out, "    const val SCHEMA_HASH: Long = 0x{hash:016x}uL.toLong()");
    let _ = writeln!(out, "}}\n");

    // Enums
    for e in &schema.enums {
        let _ = writeln!(out, "enum class {}(val wireId: Int) {{", e.name);
        for (i, v) in e.variants.iter().enumerate() {
            let sep = if i + 1 == e.variants.len() { ";" } else { "," };
            let _ = writeln!(out, "    {}({i}){sep}", v.to_uppercase().replace('-', "_"));
        }
        let _ = writeln!(out, "    fun encode(writer: IbexWireWriter) = writer.writeU16(wireId)");
        let _ = writeln!(out, "    companion object {{");
        let _ = writeln!(out, "        fun decode(reader: IbexWireReader): {} {{", e.name);
        let _ = writeln!(out, "            val id = reader.readU16()");
        let _ = writeln!(out, "            return entries.firstOrNull {{ it.wireId == id }} ?: error(\"invalid enum $id\")");
        let _ = writeln!(out, "        }}");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "}}\n");
    }

    // Records
    for r in &schema.records {
        let fields: Vec<String> = r
            .fields
            .iter()
            .map(|f| format!("val {}: {}", f.name, kotlin_type(&f.ty)))
            .collect();
        let _ = writeln!(out, "data class {}({}) {{", r.name, fields.join(", "));
        let _ = writeln!(out, "    fun encode(writer: IbexWireWriter) {{");
        for f in &r.fields {
            emit_kotlin_encode(&mut out, "        ", &f.ty, &f.name);
        }
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "    companion object {{");
        let _ = writeln!(out, "        fun decode(reader: IbexWireReader): {} {{", r.name);
        for f in &r.fields {
            emit_kotlin_decode(&mut out, "            ", &f.ty, &format!("f_{}", f.name));
        }
        let args: Vec<String> = r.fields.iter().map(|f| format!("f_{}", f.name)).collect();
        let _ = writeln!(out, "            return {}({})", r.name, args.join(", "));
        let _ = writeln!(out, "        }}");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "}}\n");
    }

    // Typed Handle value classes
    for cls in &schema.classes {
        let _ = writeln!(out, "@JvmInline value class {}Handle(val raw: IbexHandle)\n", cls.name);
    }

    // Author interface
    let _ = writeln!(out, "/** Implement this interface in pure Kotlin — zero Rust or C++ glue required. */");
    let _ = writeln!(out, "interface {pascal}Module {{");
    for op in &schema.ops {
        let suspend_kw = if op.is_async { "suspend " } else { "" };
        let mut params = vec!["ctx: IbexCallContext".to_owned()];
        for p in &op.params {
            params.push(format!("{}: {}", p.name, kotlin_type(&p.ty)));
        }
        let ret = if op.ret == NativeType::Unit {
            String::new()
        } else {
            format!(": {}", kotlin_type(&op.ret))
        };
        let _ = writeln!(out, "    {suspend_kw}fun {}({}){ret}", op.name, params.join(", "));
    }
    for cls in &schema.classes {
        let _ = writeln!(out, "    fun destroy{}(handle: {}Handle)", cls.name, cls.name);
    }
    for ev in &schema.events {
        let _ = writeln!(out, "    fun setObserving{}(active: Boolean)", pascal_case(&ev.name));
    }
    let _ = writeln!(out, "}}\n");

    // Generic JNI Adapter
    let _ = writeln!(out, "class {pascal}KotlinAdapter(");
    let _ = writeln!(out, "    private val impl: {pascal}Module,");
    let _ = writeln!(out, "    private val scope: CoroutineScope,");
    let _ = writeln!(out, ") : IbexKotlinModuleAdapter {{");
    let _ = writeln!(out, "    override val abiVersion: Int = {pascal}SchemaInfo.ABI_VERSION");
    let _ = writeln!(out, "    override val moduleName: String = {pascal}SchemaInfo.MODULE_NAME");
    let _ = writeln!(out, "    override val schemaHash: Long = {pascal}SchemaInfo.SCHEMA_HASH");
    let _ = writeln!(out, "    private val jobs = ConcurrentHashMap<Long, Job>()\n");

    let _ = writeln!(out, "    override fun dispatchSync(opId: Int, ctx: IbexCallContext, input: IbexWireInput): IbexWireOutput {{");
    let _ = writeln!(out, "        val reader = input.reader()");
    let _ = writeln!(out, "        val writer = IbexWireWriter()");
    let _ = writeln!(out, "        when (opId) {{");
    for op in schema.ops.iter().filter(|o| !o.is_async) {
        let _ = writeln!(out, "            {} -> {{", op.op_id);
        for p in &op.params {
            emit_kotlin_decode(&mut out, "                ", &p.ty, &format!("arg_{}", p.name));
        }
        let mut call_args = vec!["ctx".to_owned()];
        for p in &op.params {
            call_args.push(format!("arg_{}", p.name));
        }
        if op.ret == NativeType::Unit {
            let _ = writeln!(out, "                impl.{}({})", op.name, call_args.join(", "));
        } else {
            let _ = writeln!(out, "                val _res = impl.{}({})", op.name, call_args.join(", "));
            emit_kotlin_encode(&mut out, "                ", &op.ret, "_res");
        }
        let _ = writeln!(out, "            }}");
    }
    let _ = writeln!(out, "            else -> error(\"unknown sync op $opId\")");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "        return writer.finish()");
    let _ = writeln!(out, "    }}\n");

    let _ = writeln!(out, "    override fun dispatchAsync(opId: Int, ctx: IbexCallContext, token: IbexAsyncToken, cancelToken: Long, inbox: IbexInbox, input: IbexWireInput) {{");
    let _ = writeln!(out, "        val job = scope.launch {{");
    let _ = writeln!(out, "            try {{");
    let _ = writeln!(out, "                input.use {{ owned ->");
    let _ = writeln!(out, "                    val reader = owned.reader()");
    let _ = writeln!(out, "                    val writer = IbexWireWriter()");
    let _ = writeln!(out, "                    when (opId) {{");
    for op in schema.ops.iter().filter(|o| o.is_async) {
        let _ = writeln!(out, "                        {} -> {{", op.op_id);
        for p in &op.params {
            emit_kotlin_decode(&mut out, "                            ", &p.ty, &format!("arg_{}", p.name));
        }
        let mut call_args = vec!["ctx".to_owned()];
        for p in &op.params {
            call_args.push(format!("arg_{}", p.name));
        }
        if op.ret == NativeType::Unit {
            let _ = writeln!(out, "                            impl.{}({})", op.name, call_args.join(", "));
        } else {
            let _ = writeln!(
                out,
                "                            val _res = impl.{}({})",
                op.name,
                call_args.join(", ")
            );
            emit_kotlin_encode(&mut out, "                            ", &op.ret, "_res");
        }
        let _ = writeln!(out, "                        }}");
    }
    let _ = writeln!(out, "                        else -> error(\"unknown async op $opId\")");
    let _ = writeln!(out, "                    }}");
    let _ = writeln!(out, "                    inbox.resolve(token, writer.finish())");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }} catch (t: Throwable) {{");
    let _ = writeln!(out, "                inbox.reject(token, t::class.simpleName ?: \"NativeError\", t.message ?: \"\")");
    let _ = writeln!(out, "            }} finally {{");
    let _ = writeln!(out, "                jobs.remove(cancelToken)");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "        jobs[cancelToken] = job");
    let _ = writeln!(out, "    }}\n");

    let _ = writeln!(out, "    override fun cancelAsync(cancelToken: Long) {{ jobs.remove(cancelToken)?.cancel() }}");
    let _ = writeln!(out, "    override fun destroyHandle(classId: Int, handle: IbexHandle) {{");
    let _ = writeln!(out, "        when (classId) {{");
    for cls in &schema.classes {
        let _ = writeln!(out, "            {} -> impl.destroy{}({}Handle(handle))", cls.class_id, cls.name, cls.name);
    }
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    override fun observeEvent(eventId: Int, active: Boolean) {{");
    let _ = writeln!(out, "        when (eventId) {{");
    for ev in &schema.events {
        let _ = writeln!(out, "            {} -> impl.setObserving{}(active)", ev.event_id, pascal_case(&ev.name));
    }
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}");

    Ok(GeneratedArtifact {
        filename: format!("{pascal}Bridge.kt"),
        content: out,
    })
}

// ===========================================================================
// 3. TypeScript `.d.ts` AOT Codegen (`declare module "exact:mod/<name>"`)
// ===========================================================================

fn ts_type(ty: &NativeType) -> String {
    match ty {
        NativeType::Unit => "void".into(),
        NativeType::Bool => "boolean".into(),
        NativeType::I32 | NativeType::I64 | NativeType::F64 => "number".into(),
        NativeType::String => "string".into(),
        NativeType::Bytes | NativeType::Slab | NativeType::Frame => "Uint8Array".into(),
        NativeType::Handle(c) => c.clone(),
        NativeType::Enum(e) => e.clone(),
        NativeType::Record(r) => r.clone(),
        NativeType::Option(inner) => format!("{} | undefined", ts_type(inner)),
        NativeType::Array(inner) => format!("{}[]", ts_type(inner)),
        NativeType::Dynamic => "unknown".into(),
    }
}

/// Generate a TypeScript ambient module declaration (`declare module "exact:mod/<name>"`).
pub fn generate_ts_dts(schema: &NativeModuleSchema) -> Result<GeneratedArtifact, String> {
    schema.validate()?;
    let hash = schema.schema_hash();
    let mut out = String::with_capacity(2048);

    let _ = writeln!(out, "// GENERATED BY ibex-native-abi (LLP 0011) — DO NOT EDIT");
    let _ = writeln!(out, "// schema_hash: 0x{hash:016x}, abi_version: {IBEX_NATIVE_ABI_VERSION}");
    let _ = writeln!(out, "declare module \"exact:mod/{}\" {{", schema.module_name);

    for e in &schema.enums {
        let vars: Vec<String> = e.variants.iter().map(|v| format!("{v:?}")).collect();
        let _ = writeln!(out, "  export type {} = {};", e.name, vars.join(" | "));
    }
    for r in &schema.records {
        let _ = writeln!(out, "  export interface {} {{", r.name);
        for f in &r.fields {
            let _ = writeln!(out, "    {}: {};", f.name, ts_type(&f.ty));
        }
        let _ = writeln!(out, "  }}");
    }
    for cls in &schema.classes {
        emit_ts_class(&mut out, schema, cls);
    }
    for op in schema.ops.iter().filter(|o| o.class_id.is_none()) {
        let mut params: Vec<String> = op
            .params
            .iter()
            .map(|p| format!("{}: {}", p.name, ts_type(&p.ty)))
            .collect();
        if op.is_async {
            params.push("options?: { signal?: AbortSignal }".into());
        }
        let ret = if op.is_async {
            format!("Promise<{}>", ts_type(&op.ret))
        } else {
            ts_type(&op.ret)
        };
        let _ = writeln!(out, "  export function {}({}): {};", op.name, params.join(", "), ret);
    }
    if !schema.events.is_empty() {
        let _ = writeln!(out, "  export interface EventSubscription {{ remove(): void; }}");
        for ev in &schema.events {
            let _ = writeln!(
                out,
                "  export function addListener(event: {:?}, listener: (payload: {}) => void): EventSubscription;",
                ev.name,
                ts_type(&ev.payload)
            );
        }
        let _ = writeln!(out, "  export function removeAllListeners(event?: string): void;");
    }
    let _ = writeln!(out, "}}");

    Ok(GeneratedArtifact {
        filename: format!("{}.d.ts", schema.module_name),
        content: out,
    })
}

fn emit_ts_class(out: &mut String, schema: &NativeModuleSchema, cls: &ClassDecl) {
    let _ = writeln!(out, "  export class {} {{", cls.name);
    for op in schema.ops.iter().filter(|o| o.class_id == Some(cls.class_id)) {
        if op.is_constructor {
            let params: Vec<String> = op
                .params
                .iter()
                .map(|p| format!("{}: {}", p.name, ts_type(&p.ty)))
                .collect();
            let _ = writeln!(out, "    constructor({});", params.join(", "));
        } else {
            let start = usize::from(
                op.params
                    .first()
                    .is_some_and(|p| matches!(&p.ty, NativeType::Handle(c) if c == &cls.name)),
            );
            let mut params: Vec<String> = op.params[start..]
                .iter()
                .map(|p| format!("{}: {}", p.name, ts_type(&p.ty)))
                .collect();
            if op.is_async {
                params.push("options?: { signal?: AbortSignal }".into());
            }
            let ret = if op.is_async {
                format!("Promise<{}>", ts_type(&op.ret))
            } else {
                ts_type(&op.ret)
            };
            let _ = writeln!(out, "    {}({}): {};", op.name, params.join(", "), ret);
        }
    }
    let _ = writeln!(out, "    dispose(): void;");
    let _ = writeln!(out, "    [Symbol.dispose](): void;");
    let _ = writeln!(out, "  }}");
}
