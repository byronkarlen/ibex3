// IbexNativeABI.kt — One-time Kotlin / Android JNI support runtime for zero-Rust-glue native modules (LLP 0011).
//
// Guarantees:
// - Pure Kotlin, zero per-module C++ or Rust glue.
// - Small positional IBW1 wire payloads cross JNI as plain `ByteArray` (zero global-ref churn).
// - Large LLP 0007 attachments (`IbexBytes`, `IbexSlab`, `IbexFrame`) wrap native handles in
//   `AutoCloseable` with zero-copy `ByteBuffer` (`NewDirectByteBuffer`) views.
package dev.ibex.abi

import java.io.ByteArrayOutputStream
import java.nio.ByteBuffer
import java.nio.ByteOrder
import java.nio.charset.StandardCharsets
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.atomic.AtomicBoolean

data class IbexCallContext(
    val sessionId: Long,
    val sessionGen: Long,
    val revocationEpoch: Long,
    val requestId: Long,
    val origin: Int,
    val userActivation: Boolean,
    val foreground: Boolean,
)

data class IbexHandle(
    val id: Int,
    val generation: Int,
    val tag: Int,
    val accountPartitionEpoch: Int,
)

data class IbexAsyncToken(
    val sessionId: Long,
    val sessionGen: Long,
    val revocationEpoch: Long,
    val opId: Long,
)

/** AutoCloseable zero-copy byte buffer backed by either a retained native handle or a ByteArray. */
class IbexBytes private constructor(
    internal val nativePtr: Long,
    private val backingBuffer: ByteBuffer,
) : AutoCloseable {
    private val closed = AtomicBoolean(false)

    fun asByteBuffer(): ByteBuffer {
        check(!closed.get()) { "IbexBytes has been closed" }
        return backingBuffer.asReadOnlyBuffer()
    }

    fun toByteArray(): ByteArray {
        val dup = asByteBuffer()
        val out = ByteArray(dup.remaining())
        dup.get(out)
        return out
    }

    override fun close() {
        if (closed.compareAndSet(false, true) && nativePtr != 0L) {
            IbexJniBridge.nativeReleaseBytes(nativePtr)
        }
    }

    companion object {
        fun copyOf(bytes: ByteArray): IbexBytes = IbexBytes(0L, ByteBuffer.wrap(bytes.copyOf()))
        fun fromNative(ptr: Long, directBuf: ByteBuffer): IbexBytes = IbexBytes(ptr, directBuf)
    }
}

class IbexSlab(
    internal val nativePtr: Long,
    private val buffer: ByteBuffer,
) : AutoCloseable {
    private val closed = AtomicBoolean(false)
    fun asByteBuffer(): ByteBuffer {
        check(!closed.get()) { "IbexSlab has been closed" }
        return buffer.asReadOnlyBuffer()
    }
    override fun close() {
        if (closed.compareAndSet(false, true) && nativePtr != 0L) {
            IbexJniBridge.nativeReleaseSlab(nativePtr)
        }
    }
}

class IbexFrame(
    internal val nativePtr: Long,
    private val buffer: ByteBuffer,
    val usedElements: Int,
    val elemKind: Int,
) : AutoCloseable {
    private val closed = AtomicBoolean(false)
    fun asByteBuffer(): ByteBuffer {
        check(!closed.get()) { "IbexFrame has been closed" }
        return buffer.asReadOnlyBuffer()
    }
    override fun close() {
        if (closed.compareAndSet(false, true) && nativePtr != 0L) {
            IbexJniBridge.nativeReleaseFrame(nativePtr)
        }
    }
}

sealed class IbexDynamicValue {
    data object Undefined : IbexDynamicValue()
    data object Null : IbexDynamicValue()
    data class Bool(val value: Boolean) : IbexDynamicValue()
    data class I32(val value: Int) : IbexDynamicValue()
    data class F64(val value: Double) : IbexDynamicValue()
    data class Str(val value: String) : IbexDynamicValue()
    data class Bytes(val value: IbexBytes) : IbexDynamicValue()
    data class Arr(val items: List<IbexDynamicValue>) : IbexDynamicValue()
    data class Obj(val entries: List<Pair<String, IbexDynamicValue>>) : IbexDynamicValue()
}

class IbexWireInput(
    val data: ByteArray,
    val bytes: List<IbexBytes> = emptyList(),
    val slabs: List<IbexSlab> = emptyList(),
    val frames: List<IbexFrame> = emptyList(),
    val handles: List<IbexHandle> = emptyList(),
) : AutoCloseable {
    fun reader(): IbexWireReader = IbexWireReader(this)

    override fun close() {
        bytes.forEach { it.close() }
        slabs.forEach { it.close() }
        frames.forEach { it.close() }
    }
}

data class IbexWireOutput(
    val data: ByteArray,
    val bytes: List<IbexBytes> = emptyList(),
    val slabs: List<IbexSlab> = emptyList(),
    val frames: List<IbexFrame> = emptyList(),
    val handles: List<IbexHandle> = emptyList(),
)

/** Little-endian positional IBW1 wire reader matching `crates/ibex-native-abi/src/wire.rs`. */
class IbexWireReader(private val input: IbexWireInput) {
    private val buf: ByteBuffer = ByteBuffer.wrap(input.data).order(ByteOrder.LITTLE_ENDIAN)

    fun readU8(): Int = buf.get().toInt() and 0xFF
    fun readBool(): Boolean = readU8() != 0
    fun readU16(): Int = buf.short.toInt() and 0xFFFF
    fun readI32(): Int = buf.int
    fun readU32(): Int = buf.int
    fun readI64(): Long = buf.long
    fun readF64(): Double = buf.double

    fun readString(): String {
        val len = readU32()
        val arr = ByteArray(len)
        buf.get(arr)
        return String(arr, StandardCharsets.UTF_8)
    }

    fun readBytes(): IbexBytes = input.bytes[readU16()]
    fun readSlab(): IbexSlab = input.slabs[readU16()]
    fun readFrame(): IbexFrame = input.frames[readU16()]
    fun readHandle(): IbexHandle = input.handles[readU16()]

    fun readDynamic(): IbexDynamicValue = when (val tag = readU8()) {
        0 -> IbexDynamicValue.Undefined
        1 -> IbexDynamicValue.Null
        2 -> IbexDynamicValue.Bool(false)
        3 -> IbexDynamicValue.Bool(true)
        4 -> IbexDynamicValue.I32(readI32())
        5 -> IbexDynamicValue.F64(readF64())
        6 -> IbexDynamicValue.Str(readString())
        7 -> IbexDynamicValue.Bytes(readBytes())
        8 -> IbexDynamicValue.Arr(List(readU32()) { readDynamic() })
        9 -> IbexDynamicValue.Obj(List(readU32()) { readString() to readDynamic() })
        else -> error("invalid dynamic wire tag $tag")
    }
}

/** Little-endian positional IBW1 wire writer matching `crates/ibex-native-abi/src/wire.rs`. */
class IbexWireWriter {
    private val out = ByteArrayOutputStream(64)
    private val scratch = ByteBuffer.allocate(8).order(ByteOrder.LITTLE_ENDIAN)
    private val bytes = mutableListOf<IbexBytes>()
    private val slabs = mutableListOf<IbexSlab>()
    private val frames = mutableListOf<IbexFrame>()
    private val handles = mutableListOf<IbexHandle>()

    fun writeU8(v: Int) { out.write(v and 0xFF) }
    fun writeBool(v: Boolean) { writeU8(if (v) 1 else 0) }
    fun writeU16(v: Int) {
        scratch.clear()
        scratch.putShort(v.toShort())
        out.write(scratch.array(), 0, 2)
    }
    fun writeI32(v: Int) {
        scratch.clear()
        scratch.putInt(v)
        out.write(scratch.array(), 0, 4)
    }
    fun writeU32(v: Int) = writeI32(v)
    fun writeI64(v: Long) {
        scratch.clear()
        scratch.putLong(v)
        out.write(scratch.array(), 0, 8)
    }
    fun writeF64(v: Double) {
        scratch.clear()
        scratch.putDouble(v)
        out.write(scratch.array(), 0, 8)
    }
    fun writeString(s: String) {
        val utf8 = s.toByteArray(StandardCharsets.UTF_8)
        writeU32(utf8.size)
        out.write(utf8)
    }
    fun writeBytes(b: IbexBytes) {
        val idx = bytes.size
        bytes.add(b)
        writeU16(idx)
    }
    fun writeSlab(s: IbexSlab) {
        val idx = slabs.size
        slabs.add(s)
        writeU16(idx)
    }
    fun writeFrame(f: IbexFrame) {
        val idx = frames.size
        frames.add(f)
        writeU16(idx)
    }
    fun writeHandle(h: IbexHandle) {
        val idx = handles.size
        handles.add(h)
        writeU16(idx)
    }
    fun writeDynamic(v: IbexDynamicValue) {
        when (v) {
            IbexDynamicValue.Undefined -> writeU8(0)
            IbexDynamicValue.Null -> writeU8(1)
            is IbexDynamicValue.Bool -> writeU8(if (v.value) 3 else 2)
            is IbexDynamicValue.I32 -> { writeU8(4); writeI32(v.value) }
            is IbexDynamicValue.F64 -> { writeU8(5); writeF64(v.value) }
            is IbexDynamicValue.Str -> { writeU8(6); writeString(v.value) }
            is IbexDynamicValue.Bytes -> { writeU8(7); writeBytes(v.value) }
            is IbexDynamicValue.Arr -> {
                writeU8(8)
                writeU32(v.items.size)
                v.items.forEach { writeDynamic(it) }
            }
            is IbexDynamicValue.Obj -> {
                writeU8(9)
                writeU32(v.entries.size)
                v.entries.forEach { (k, dv) -> writeString(k); writeDynamic(dv) }
            }
        }
    }

    fun finish(): IbexWireOutput = IbexWireOutput(
        data = out.toByteArray(),
        bytes = bytes.toList(),
        slabs = slabs.toList(),
        frames = frames.toList(),
        handles = handles.toList(),
    )
}

/** Thread-safe closable native inbox handle retained by Kotlin coroutines / event emitters. */
class IbexInbox(private val nativeInboxPtr: Long) : AutoCloseable {
    private val closed = AtomicBoolean(false)

    fun resolve(token: IbexAsyncToken, output: IbexWireOutput): Boolean {
        if (closed.get()) return false
        return IbexJniBridge.nativeAsyncResolve(
            nativeInboxPtr,
            token.sessionId, token.sessionGen, token.revocationEpoch, token.opId,
            output.data,
            output.bytes.map { it.toByteArray() }.toTypedArray(),
        )
    }

    fun reject(token: IbexAsyncToken, code: String, message: String): Boolean {
        if (closed.get()) return false
        return IbexJniBridge.nativeAsyncReject(
            nativeInboxPtr,
            token.sessionId, token.sessionGen, token.revocationEpoch, token.opId,
            code, message,
        )
    }

    fun emitEvent(moduleId: Int, eventId: Int, output: IbexWireOutput): Boolean {
        if (closed.get()) return false
        return IbexJniBridge.nativeEmitEvent(
            nativeInboxPtr, moduleId, eventId, output.data,
            output.bytes.map { it.toByteArray() }.toTypedArray(),
        )
    }

    override fun close() {
        if (closed.compareAndSet(false, true) && nativeInboxPtr != 0L) {
            IbexJniBridge.nativeReleaseInbox(nativeInboxPtr)
        }
    }
}

interface IbexKotlinModuleAdapter {
    val abiVersion: Int
    val moduleName: String
    val schemaHash: Long
    fun dispatchSync(opId: Int, ctx: IbexCallContext, input: IbexWireInput): IbexWireOutput
    fun dispatchAsync(opId: Int, ctx: IbexCallContext, token: IbexAsyncToken, cancelToken: Long, inbox: IbexInbox, input: IbexWireInput)
    fun cancelAsync(cancelToken: Long)
    fun destroyHandle(classId: Int, handle: IbexHandle)
    fun observeEvent(eventId: Int, active: Boolean)
}

/** Single generic JNI dispatcher shared by ALL Kotlin native modules (zero per-module JNI/C++!). */
object IbexJniBridge {
    private val adapters = ConcurrentHashMap<String, IbexKotlinModuleAdapter>()

    fun register(adapter: IbexKotlinModuleAdapter) {
        adapters[adapter.moduleName] = adapter
    }

    @JvmStatic
    fun dispatchSyncFromNative(
        moduleName: String,
        opId: Int,
        sessionId: Long,
        sessionGen: Long,
        revocationEpoch: Long,
        requestId: Long,
        origin: Int,
        userActivation: Boolean,
        foreground: Boolean,
        wireData: ByteArray,
    ): ByteArray {
        val adapter = requireNotNull(adapters[moduleName]) { "unregistered Kotlin module $moduleName" }
        val ctx = IbexCallContext(sessionId, sessionGen, revocationEpoch, requestId, origin, userActivation, foreground)
        return IbexWireInput(wireData).use { input ->
            adapter.dispatchSync(opId, ctx, input).data
        }
    }

    @JvmStatic
    fun cancelAsyncFromNative(moduleName: String, cancelToken: Long) {
        adapters[moduleName]?.cancelAsync(cancelToken)
    }

    @JvmStatic
    fun destroyHandleFromNative(
        moduleName: String,
        classId: Int,
        id: Int,
        generation: Int,
        tag: Int,
        accountPartitionEpoch: Int,
    ) {
        adapters[moduleName]?.destroyHandle(classId, IbexHandle(id, generation, tag, accountPartitionEpoch))
    }

    @JvmStatic
    fun observeEventFromNative(moduleName: String, eventId: Int, active: Boolean) {
        adapters[moduleName]?.observeEvent(eventId, active)
    }

    @JvmStatic external fun nativeReleaseBytes(ptr: Long)
    @JvmStatic external fun nativeReleaseSlab(ptr: Long)
    @JvmStatic external fun nativeReleaseFrame(ptr: Long)
    @JvmStatic external fun nativeReleaseInbox(ptr: Long)
    @JvmStatic external fun nativeAsyncResolve(
        inboxPtr: Long,
        sessionId: Long,
        sessionGen: Long,
        revocationEpoch: Long,
        opId: Long,
        wireData: ByteArray,
        bytesAttachments: Array<ByteArray>,
    ): Boolean
    @JvmStatic external fun nativeAsyncReject(
        inboxPtr: Long,
        sessionId: Long,
        sessionGen: Long,
        revocationEpoch: Long,
        opId: Long,
        code: String,
        message: String,
    ): Boolean
    @JvmStatic external fun nativeEmitEvent(
        inboxPtr: Long,
        moduleId: Int,
        eventId: Int,
        wireData: ByteArray,
        bytesAttachments: Array<ByteArray>,
    ): Boolean
}
