# Zero-filled frame writers retain bytes in the exposed backing buffer

**Status:** Closed
**Resolution:** Zero-filled the entire exposed FrameBuffer backing slice in FrameWriter::new so trailing bytes beyond byte_len cannot leak prior frame data.
**Systems:** Seam, FrameBuffer, VM
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06

The pool rounds short allocations up to 16 bytes and reuses buffers by that rounded size. On reuse, `acquire_writer(..., zero_fill = true)` clears only the requested view length. The VM uses the full box length for the JavaScript `ArrayBuffer.byteLength`, so the backing buffer still contains previous frame data outside the new typed view. The same distinction matters for a zero-element writer. [Pool reuse](../crates/ibex-seam/src/frame_buffer.rs#L34) · [Zero fill](../crates/ibex-seam/src/frame_buffer.rs#L108) · [Exposed length](../crates/ibex-vm/src/typed_array.rs#L99)

Clear the entire JS-visible backing when zero fill is requested, or expose only the logical length. Verify that every visible byte of a smaller recycled allocation starts at zero. Found by tracing allocation and publication.

Reviewed at `9bce902`.
