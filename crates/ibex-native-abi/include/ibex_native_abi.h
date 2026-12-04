/*
 * ibex_native_abi.h — Versioned C-ABI for Direct JS <-> Swift 6 / Kotlin Native Modules (LLP 0011).
 *
 * Guarantees:
 * - Zero raw GC-heap (`cage_base` / `HeapPtr32`) pointers ever cross this boundary.
 * - All arguments and results cross in schema-directed positional `IBW1` wire buffers plus
 *   zero-copy `LLP 0007` refcounted attachments (`IbexSharedBytes`, `IbexTypedSlab`,
 *   `IbexPublishedFrame`, `IbexHandleC`).
 * - Synchronous invocations (`invoke_sync`) are unconditionally non-reentrant into the JS VM.
 * - Asynchronous invocations (`invoke_async`) and event emissions (`ibex_emit_event`) post into
 *   a thread-safe, refcounted, closable `IbexNativeInbox` that safely outlives `Vm`.
 */

#ifndef IBEX_NATIVE_ABI_H
#define IBEX_NATIVE_ABI_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define IBEX_NATIVE_ABI_VERSION 1u

/* Opaque refcounted LLP 0007 handles from ibex-seam (ffi.rs) */
typedef struct IbexSharedBytes IbexSharedBytes;
typedef struct IbexTypedSlab IbexTypedSlab;
typedef struct IbexPublishedFrame IbexPublishedFrame;

/* Opaque thread-safe closable inbox handle owned via retain/release */
typedef struct IbexNativeInbox IbexNativeInbox;

/* Opaque mutable output buffer passed into invoke_sync */
typedef struct IbexWireOut IbexWireOut;

/* Call origin matching ExactModules.swift CallOrigin */
typedef enum IbexCallOrigin {
  IBEX_ORIGIN_APP = 0,
  IBEX_ORIGIN_USER_GESTURE = 1,
  IBEX_ORIGIN_SYSTEM_WAKE = 2,
  IBEX_ORIGIN_INTERNAL = 3,
} IbexCallOrigin;

/* Read-only host-minted call context (never forged by foreign code) */
typedef struct IbexCallContextC {
  uint64_t session_id;
  uint64_t session_gen;
  uint64_t revocation_epoch;
  uint64_t request_id;
  uint32_t origin;
  uint8_t user_activation;
  uint8_t foreground;
  uint16_t reserved;
} IbexCallContextC;

/* Generational, partition-fenced native handle identity (LLP 0007 OpaqueHandleId) */
typedef struct IbexHandleC {
  uint32_t id;
  uint32_t generation;
  uint16_t tag;
  uint16_t reserved;
  uint32_t account_partition_epoch;
} IbexHandleC;

/* Generation-fenced async completion token */
typedef struct IbexAsyncTokenC {
  uint64_t session_id;
  uint64_t session_gen;
  uint64_t revocation_epoch;
  uint64_t op_id;
} IbexAsyncTokenC;

/* Borrowed attachment table (valid for duration of invoke_sync or retained before returning) */
typedef struct IbexWireSliceC {
  const uint8_t* data;
  size_t len;
  const IbexSharedBytes* const* bytes_items;
  size_t bytes_count;
  const IbexTypedSlab* const* slab_items;
  size_t slab_count;
  const IbexPublishedFrame* const* frame_items;
  size_t frame_count;
  const IbexHandleC* handle_items;
  size_t handle_count;
} IbexWireSliceC;

/*
 * Static module vtable registered once by Swift 6 (`@_cdecl`) or Kotlin/JNI bridge.
 * Return codes for invoke_sync / invoke_async:
 *   0 = OK
 *  -1 = Error written to out_buf (or rejected asynchronously)
 */
typedef struct IbexNativeVTable {
  uint32_t abi_version;
  uint32_t reserved;
  uint64_t schema_hash;
  const uint8_t* module_name_ptr;
  size_t module_name_len;
  void* userdata;

  int32_t (*invoke_sync)(
      void* userdata,
      uint16_t op_id,
      const IbexCallContextC* ctx,
      const IbexWireSliceC* args,
      IbexWireOut* out_buf);

  int32_t (*invoke_async)(
      void* userdata,
      uint16_t op_id,
      const IbexCallContextC* ctx,
      IbexAsyncTokenC token,
      uint64_t cancel_token,
      IbexNativeInbox* inbox,
      const IbexWireSliceC* args);

  void (*cancel_async)(void* userdata, uint64_t cancel_token);
  void (*destroy_handle)(void* userdata, uint16_t class_id, IbexHandleC handle);
  void (*observe_event)(void* userdata, uint16_t event_id, uint8_t active);
} IbexNativeVTable;

/* Synchronous output buffer helpers (called inside invoke_sync) */
uint8_t ibex_wire_out_write(IbexWireOut* out, const uint8_t* data, size_t len);
uint8_t ibex_wire_out_set_error(
    IbexWireOut* out,
    const uint8_t* code_ptr,
    size_t code_len,
    const uint8_t* msg_ptr,
    size_t msg_len);
uint16_t ibex_wire_out_push_bytes_copy(IbexWireOut* out, const uint8_t* data, size_t len);
uint16_t ibex_wire_out_push_bytes_ref(IbexWireOut* out, const IbexSharedBytes* handle);
uint16_t ibex_wire_out_push_slab_ref(IbexWireOut* out, const IbexTypedSlab* handle);
uint16_t ibex_wire_out_push_frame_ref(IbexWireOut* out, const IbexPublishedFrame* handle);
uint16_t ibex_wire_out_push_handle(IbexWireOut* out, IbexHandleC handle);

/* Thread-safe closable inbox helpers (callable from ANY Swift/Kotlin thread) */
IbexNativeInbox* ibex_inbox_retain(const IbexNativeInbox* inbox);
void ibex_inbox_release(IbexNativeInbox* inbox);
uint8_t ibex_async_resolve(
    const IbexNativeInbox* inbox,
    IbexAsyncTokenC token,
    const IbexWireSliceC* result);
uint8_t ibex_async_reject(
    const IbexNativeInbox* inbox,
    IbexAsyncTokenC token,
    const uint8_t* code_ptr,
    size_t code_len,
    const uint8_t* msg_ptr,
    size_t msg_len);
uint8_t ibex_emit_event(
    const IbexNativeInbox* inbox,
    uint32_t module_id,
    uint16_t event_id,
    const IbexWireSliceC* payload);

/* LLP 0007 SharedBytes creation helper for Swift/Kotlin return values */
IbexSharedBytes* ibex_bytes_from_copy(const uint8_t* data, size_t len);

#ifdef __cplusplus
}
#endif

#endif /* IBEX_NATIVE_ABI_H */
