// IbexNativeABI.swift — One-time Swift 6 support runtime for zero-Rust-glue native modules (LLP 0011).
//
// Guarantees:
// - Strict Swift 6 concurrency (`-swift-version 6`), zero Objective-C++.
// - Positional little-endian `IBW1` wire reader/writer matching `crates/ibex-native-abi/src/wire.rs`.
// - Zero-copy refcounted LLP 0007 attachments (`IbexBytes` -> `Data(bytesNoCopy:)`, `IbexOpaqueSlab`,
//   `IbexOpaqueFrame`) with deterministic `deinit` release.

@_exported import CIbexNativeABI
import Foundation

extension IbexCallContextC: @retroactive @unchecked Sendable {}
extension IbexAsyncTokenC: @retroactive @unchecked Sendable {}
extension IbexHandleC: @retroactive @unchecked Sendable, @retroactive Equatable, @retroactive Hashable {
    public static func == (lhs: IbexHandleC, rhs: IbexHandleC) -> Bool {
        lhs.id == rhs.id
            && lhs.generation == rhs.generation
            && lhs.tag == rhs.tag
            && lhs.account_partition_epoch == rhs.account_partition_epoch
    }

    public func hash(into hasher: inout Hasher) {
        hasher.combine(id)
        hasher.combine(generation)
        hasher.combine(tag)
        hasher.combine(account_partition_epoch)
    }
}

public enum IbexWireError: Error, Sendable, Equatable {
    case unexpectedEof
    case invalidUtf8
    case invalidTag(UInt8)
    case invalidEnum(UInt16)
    case invalidAttachment(UInt16)
    case unknownOp(UInt16)
    case custom(code: String, message: String)
}

/// Strictly typed Sendable representation for explicit `Dynamic` (`unknown`) wire fields.
public enum IbexDynamicValue: Sendable, Equatable {
    case undefined
    case null
    case bool(Bool)
    case i32(Int32)
    case f64(Double)
    case string(String)
    case bytes(IbexBytes)
    case array([IbexDynamicValue])
    case object([(String, IbexDynamicValue)])
}

/// Immutable, refcounted, Sendable zero-copy byte buffer backed by `IbexSharedBytes`.
public final class IbexBytes: @unchecked Sendable, Equatable {
    fileprivate let raw: OpaquePointer?

    public init(retaining borrowed: OpaquePointer?) {
        if let borrowed {
            self.raw = ibex_bytes_retain(borrowed)
        } else {
            self.raw = nil
        }
    }

    public init(copying data: Data) {
        if data.isEmpty {
            self.raw = ibex_bytes_from_copy(nil, 0)
        } else {
            self.raw = data.withUnsafeBytes { buf in
                ibex_bytes_from_copy(buf.bindMemory(to: UInt8.self).baseAddress, buf.count)
            }
        }
    }

    public init(copying bytes: [UInt8]) {
        if bytes.isEmpty {
            self.raw = ibex_bytes_from_copy(nil, 0)
        } else {
            self.raw = bytes.withUnsafeBufferPointer { buf in
                ibex_bytes_from_copy(buf.baseAddress, buf.count)
            }
        }
    }

    deinit {
        if let raw {
            ibex_bytes_release(raw)
        }
    }

    public var count: Int {
        guard let raw else { return 0 }
        return Int(ibex_bytes_len(raw))
    }

    /// Borrow a zero-copy `Data` view valid while `self` is alive (or retained via deallocator).
    public func asDataNoCopy() -> Data {
        guard let raw else { return Data() }
        let len = Int(ibex_bytes_len(raw))
        guard len > 0, let ptr = ibex_bytes_ptr(raw) else { return Data() }
        let retained = ibex_bytes_retain(raw)
        return Data(
            bytesNoCopy: UnsafeMutableRawPointer(mutating: ptr),
            count: len,
            deallocator: .custom { _, _ in
                if let retained {
                    ibex_bytes_release(retained)
                }
            }
        )
    }

    public static func == (lhs: IbexBytes, rhs: IbexBytes) -> Bool {
        lhs.asDataNoCopy() == rhs.asDataNoCopy()
    }
}

/// Immutable, refcounted, Sendable `LLP 0007` TypedSlab handle.
public final class IbexOpaqueSlab: @unchecked Sendable, Equatable {
    fileprivate let raw: OpaquePointer?

    public init(retaining borrowed: OpaquePointer?) {
        self.raw = borrowed.flatMap { ibex_slab_retain($0) }
    }

    deinit {
        if let raw { ibex_slab_release(raw) }
    }

    public var byteCount: Int {
        guard let raw else { return 0 }
        return Int(ibex_slab_bytes_len(raw))
    }

    public static func == (lhs: IbexOpaqueSlab, rhs: IbexOpaqueSlab) -> Bool {
        lhs.raw == rhs.raw
    }
}

/// Immutable, refcounted, Sendable `LLP 0007` PublishedFrame handle.
public final class IbexOpaqueFrame: @unchecked Sendable, Equatable {
    fileprivate let raw: OpaquePointer?

    public init(retaining borrowed: OpaquePointer?) {
        self.raw = borrowed.flatMap { ibex_frame_retain($0) }
    }

    deinit {
        if let raw { ibex_frame_release(raw) }
    }

    public var byteCount: Int {
        guard let raw else { return 0 }
        return Int(ibex_frame_byte_len(raw))
    }

    public var usedElements: Int {
        guard let raw else { return 0 }
        return Int(ibex_frame_used_elems(raw))
    }

    public static func == (lhs: IbexOpaqueFrame, rhs: IbexOpaqueFrame) -> Bool {
        lhs.raw == rhs.raw
    }
}

/// Owned, Sendable snapshot of an `IbexWireSliceC` retained for async Swift `Task` execution.
public struct IbexOwnedWireInput: Sendable {
    fileprivate let data: [UInt8]
    fileprivate let bytes: [IbexBytes]
    fileprivate let slabs: [IbexOpaqueSlab]
    fileprivate let frames: [IbexOpaqueFrame]
    fileprivate let handles: [IbexHandleC]

    public init(borrowing slice: IbexWireSliceC) {
        if let ptr = slice.data, slice.len > 0 {
            self.data = Array(UnsafeBufferPointer(start: ptr, count: slice.len))
        } else {
            self.data = []
        }
        var b: [IbexBytes] = []
        if let items = slice.bytes_items, slice.bytes_count > 0 {
            b.reserveCapacity(slice.bytes_count)
            for i in 0..<slice.bytes_count {
                b.append(IbexBytes(retaining: items[i]))
            }
        }
        self.bytes = b

        var sl: [IbexOpaqueSlab] = []
        if let items = slice.slab_items, slice.slab_count > 0 {
            sl.reserveCapacity(slice.slab_count)
            for i in 0..<slice.slab_count {
                sl.append(IbexOpaqueSlab(retaining: items[i]))
            }
        }
        self.slabs = sl

        var fr: [IbexOpaqueFrame] = []
        if let items = slice.frame_items, slice.frame_count > 0 {
            fr.reserveCapacity(slice.frame_count)
            for i in 0..<slice.frame_count {
                fr.append(IbexOpaqueFrame(retaining: items[i]))
            }
        }
        self.frames = fr

        if let items = slice.handle_items, slice.handle_count > 0 {
            self.handles = Array(UnsafeBufferPointer(start: items, count: slice.handle_count))
        } else {
            self.handles = []
        }
    }

    public func makeReader() -> IbexWireReader {
        IbexWireReader(owned: self)
    }
}

/// Little-endian positional `IBW1` wire reader matching `crates/ibex-native-abi/src/wire.rs`.
public struct IbexWireReader {
    private let data: [UInt8]
    private var pos: Int = 0
    private let bytes: [IbexBytes]
    private let slabs: [IbexOpaqueSlab]
    private let frames: [IbexOpaqueFrame]
    private let handles: [IbexHandleC]

    public init(slice: IbexWireSliceC) {
        let owned = IbexOwnedWireInput(borrowing: slice)
        self.init(owned: owned)
    }

    fileprivate init(owned: IbexOwnedWireInput) {
        self.data = owned.data
        self.bytes = owned.bytes
        self.slabs = owned.slabs
        self.frames = owned.frames
        self.handles = owned.handles
    }

    private mutating func take(_ n: Int) throws -> ArraySlice<UInt8> {
        guard n >= 0, pos + n <= data.count else { throw IbexWireError.unexpectedEof }
        let out = data[pos..<(pos + n)]
        pos += n
        return out
    }

    public mutating func readU8() throws -> UInt8 {
        let s = try take(1)
        return s[s.startIndex]
    }

    public mutating func readBool() throws -> Bool {
        try readU8() != 0
    }

    public mutating func readU16() throws -> UInt16 {
        let s = try take(2)
        let i = s.startIndex
        return UInt16(s[i]) | (UInt16(s[i + 1]) << 8)
    }

    public mutating func readU32() throws -> UInt32 {
        let s = try take(4)
        let i = s.startIndex
        return UInt32(s[i])
            | (UInt32(s[i + 1]) << 8)
            | (UInt32(s[i + 2]) << 16)
            | (UInt32(s[i + 3]) << 24)
    }

    public mutating func readI32() throws -> Int32 {
        Int32(bitPattern: try readU32())
    }

    public mutating func readI64() throws -> Int64 {
        let lo = UInt64(try readU32())
        let hi = UInt64(try readU32())
        return Int64(bitPattern: lo | (hi << 32))
    }

    public mutating func readF64() throws -> Double {
        let lo = UInt64(try readU32())
        let hi = UInt64(try readU32())
        return Double(bitPattern: lo | (hi << 32))
    }

    public mutating func readString() throws -> String {
        let len = Int(try readU32())
        let slice = try take(len)
        guard let str = String(bytes: slice, encoding: .utf8) else {
            throw IbexWireError.invalidUtf8
        }
        return str
    }

    public mutating func readBytes() throws -> IbexBytes {
        let idx = try readU16()
        guard Int(idx) < bytes.count else { throw IbexWireError.invalidAttachment(idx) }
        return bytes[Int(idx)]
    }

    public mutating func readSlab() throws -> IbexOpaqueSlab {
        let idx = try readU16()
        guard Int(idx) < slabs.count else { throw IbexWireError.invalidAttachment(idx) }
        return slabs[Int(idx)]
    }

    public mutating func readFrame() throws -> IbexOpaqueFrame {
        let idx = try readU16()
        guard Int(idx) < frames.count else { throw IbexWireError.invalidAttachment(idx) }
        return frames[Int(idx)]
    }

    public mutating func readHandle() throws -> IbexHandleC {
        let idx = try readU16()
        guard Int(idx) < handles.count else { throw IbexWireError.invalidAttachment(idx) }
        return handles[Int(idx)]
    }

    public mutating func readOption<T>(_ body: (inout IbexWireReader) throws -> T) throws -> T? {
        let tag = try readU8()
        if tag == 0 { return nil }
        return try body(&self)
    }

    public mutating func readArray<T>(_ body: (inout IbexWireReader) throws -> T) throws -> [T] {
        let count = Int(try readU32())
        var out: [T] = []
        out.reserveCapacity(min(count, 1024))
        for _ in 0..<count {
            out.append(try body(&self))
        }
        return out
    }

    public mutating func readDynamic() throws -> IbexDynamicValue {
        let tag = try readU8()
        switch tag {
        case 0: return .undefined
        case 1: return .null
        case 2: return .bool(false)
        case 3: return .bool(true)
        case 4: return .i32(try readI32())
        case 5: return .f64(try readF64())
        case 6: return .string(try readString())
        case 7: return .bytes(try readBytes())
        case 8: return .array(try readArray { try $0.readDynamic() })
        case 9:
            let count = Int(try readU32())
            var pairs: [(String, IbexDynamicValue)] = []
            pairs.reserveCapacity(min(count, 256))
            for _ in 0..<count {
                let k = try readString()
                let v = try readDynamic()
                pairs.append((k, v))
            }
            return .object(pairs)
        default:
            throw IbexWireError.invalidTag(tag)
        }
    }
}

/// Little-endian positional `IBW1` wire writer flushing directly to `IbexWireOut` or `IbexNativeInbox`.
public struct IbexWireWriter {
    private var data: [UInt8] = []
    private var bytes: [IbexBytes] = []
    private var slabs: [IbexOpaqueSlab] = []
    private var frames: [IbexOpaqueFrame] = []
    private var handles: [IbexHandleC] = []

    public init() {
        data.reserveCapacity(64)
    }

    public mutating func writeU8(_ v: UInt8) { data.append(v) }
    public mutating func writeBool(_ v: Bool) { data.append(v ? 1 : 0) }

    public mutating func writeU16(_ v: UInt16) {
        data.append(UInt8(truncatingIfNeeded: v))
        data.append(UInt8(truncatingIfNeeded: v >> 8))
    }

    public mutating func writeU32(_ v: UInt32) {
        data.append(UInt8(truncatingIfNeeded: v))
        data.append(UInt8(truncatingIfNeeded: v >> 8))
        data.append(UInt8(truncatingIfNeeded: v >> 16))
        data.append(UInt8(truncatingIfNeeded: v >> 24))
    }

    public mutating func writeI32(_ v: Int32) { writeU32(UInt32(bitPattern: v)) }

    public mutating func writeI64(_ v: Int64) {
        let u = UInt64(bitPattern: v)
        writeU32(UInt32(truncatingIfNeeded: u))
        writeU32(UInt32(truncatingIfNeeded: u >> 32))
    }

    public mutating func writeF64(_ v: Double) {
        let u = v.bitPattern
        writeU32(UInt32(truncatingIfNeeded: u))
        writeU32(UInt32(truncatingIfNeeded: u >> 32))
    }

    public mutating func writeString(_ s: String) {
        let utf8 = Array(s.utf8)
        writeU32(UInt32(utf8.count))
        data.append(contentsOf: utf8)
    }

    public mutating func writeBytes(_ b: IbexBytes) {
        let idx = UInt16(bytes.count)
        bytes.append(b)
        writeU16(idx)
    }

    public mutating func writeSlab(_ s: IbexOpaqueSlab) {
        let idx = UInt16(slabs.count)
        slabs.append(s)
        writeU16(idx)
    }

    public mutating func writeFrame(_ f: IbexOpaqueFrame) {
        let idx = UInt16(frames.count)
        frames.append(f)
        writeU16(idx)
    }

    public mutating func writeHandle(_ h: IbexHandleC) {
        let idx = UInt16(handles.count)
        handles.append(h)
        writeU16(idx)
    }

    public mutating func writeDynamic(_ v: IbexDynamicValue) {
        switch v {
        case .undefined: writeU8(0)
        case .null: writeU8(1)
        case .bool(false): writeU8(2)
        case .bool(true): writeU8(3)
        case .i32(let n): writeU8(4); writeI32(n)
        case .f64(let f): writeU8(5); writeF64(f)
        case .string(let s): writeU8(6); writeString(s)
        case .bytes(let b): writeU8(7); writeBytes(b)
        case .array(let arr):
            writeU8(8)
            writeU32(UInt32(arr.count))
            for item in arr { writeDynamic(item) }
        case .object(let pairs):
            writeU8(9)
            writeU32(UInt32(pairs.count))
            for (k, val) in pairs {
                writeString(k)
                writeDynamic(val)
            }
        }
    }

    /// Flush encoded bytes and attachments into a synchronous `IbexWireOut*`.
    public func flush(into out: OpaquePointer) {
        for b in bytes { _ = ibex_wire_out_push_bytes_ref(out, b.raw) }
        for s in slabs { _ = ibex_wire_out_push_slab_ref(out, s.raw) }
        for f in frames { _ = ibex_wire_out_push_frame_ref(out, f.raw) }
        for h in handles { _ = ibex_wire_out_push_handle(out, h) }
        if !data.isEmpty {
            data.withUnsafeBufferPointer { buf in
                _ = ibex_wire_out_write(out, buf.baseAddress, buf.count)
            }
        }
    }

    /// Resolve a pending async operation on a retained `IbexNativeInbox*`.
    public func resolveAsync(inbox: OpaquePointer?, token: IbexAsyncTokenC) {
        withWireSlice { slice in
            var s = slice
            _ = ibex_async_resolve(inbox, token, &s)
        }
    }

    /// Emit a bounded module event onto a retained `IbexNativeInbox*`.
    public func emitEvent(inbox: OpaquePointer?, moduleId: UInt32, eventId: UInt16) -> Bool {
        withWireSlice { slice in
            var s = slice
            return ibex_emit_event(inbox, moduleId, eventId, &s) != 0
        }
    }

    private func withWireSlice<R>(_ body: (IbexWireSliceC) -> R) -> R {
        let bPtrs: [OpaquePointer?] = bytes.map(\.raw)
        let sPtrs: [OpaquePointer?] = slabs.map(\.raw)
        let fPtrs: [OpaquePointer?] = frames.map(\.raw)
        return data.withUnsafeBufferPointer { dBuf in
            bPtrs.withUnsafeBufferPointer { bBuf in
                sPtrs.withUnsafeBufferPointer { sBuf in
                    fPtrs.withUnsafeBufferPointer { fBuf in
                        handles.withUnsafeBufferPointer { hBuf in
                            let slice = IbexWireSliceC(
                                data: dBuf.baseAddress,
                                len: dBuf.count,
                                bytes_items: bBuf.baseAddress,
                                bytes_count: bBuf.count,
                                slab_items: sBuf.baseAddress,
                                slab_count: sBuf.count,
                                frame_items: fBuf.baseAddress,
                                frame_count: fBuf.count,
                                handle_items: hBuf.baseAddress,
                                handle_count: hBuf.count
                            )
                            return body(slice)
                        }
                    }
                }
            }
        }
    }

    public static func writeError(_ error: Error, into out: OpaquePointer) {
        let (code, msg) = formatError(error)
        let cBytes = Array(code.utf8)
        let mBytes = Array(msg.utf8)
        cBytes.withUnsafeBufferPointer { cBuf in
            mBytes.withUnsafeBufferPointer { mBuf in
                _ = ibex_wire_out_set_error(out, cBuf.baseAddress, cBuf.count, mBuf.baseAddress, mBuf.count)
            }
        }
    }

    public static func rejectAsync(inbox: OpaquePointer?, token: IbexAsyncTokenC, error: Error) {
        let (code, msg) = formatError(error)
        let cBytes = Array(code.utf8)
        let mBytes = Array(msg.utf8)
        cBytes.withUnsafeBufferPointer { cBuf in
            mBytes.withUnsafeBufferPointer { mBuf in
                _ = ibex_async_reject(inbox, token, cBuf.baseAddress, cBuf.count, mBuf.baseAddress, mBuf.count)
            }
        }
    }

    private static func formatError(_ error: Error) -> (String, String) {
        if let we = error as? IbexWireError {
            if case let .custom(code, msg) = we {
                return (code, msg)
            }
            return ("NativeWireError", String(describing: we))
        }
        return ("NativeError", String(describing: error))
    }
}
