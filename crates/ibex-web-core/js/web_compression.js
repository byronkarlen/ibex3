// WHATWG Compression Streams Standard (`CompressionStream`, `DecompressionStream`).
//
// Incremental chunk-by-chunk streaming `"gzip"`, `"deflate"`, and `"deflate-raw"` codecs
// backed by `flate2` in `src/compression.rs`, wrapped over WHATWG `TransformStream`.
//
// @ref LLP 0010#layer-2-spec-closed-modular-opt-in-web-core-cratesibex-web-core — opt-in Compression Streams

export function init(bridge) {
  function validateFormat(format, ctorName) {
    const fmt = String(format);
    if (fmt !== "gzip" && fmt !== "deflate" && fmt !== "deflate-raw") {
      throw new TypeError(
        "Failed to construct '" + ctorName + "': Unsupported compression format: '" + fmt + "'"
      );
    }
    return fmt;
  }

  function toUint8Array(chunk) {
    if (chunk instanceof Uint8Array) {
      return chunk;
    }
    if (chunk instanceof ArrayBuffer) {
      return new Uint8Array(chunk);
    }
    if (ArrayBuffer.isView(chunk)) {
      return new Uint8Array(chunk.buffer, chunk.byteOffset, chunk.byteLength);
    }
    throw new TypeError(
      "The provided value is not of type '(ArrayBuffer or ArrayBufferView)'"
    );
  }

  function createCodecTransform(isCompress, format, ctorName) {
    const fmt = validateFormat(format, ctorName);
    const id = bridge.create(isCompress, fmt);
    let closed = false;

    function abortHandle() {
      if (!closed) {
        closed = true;
        bridge.abort(id);
      }
    }

    return new TransformStream({
      transform(chunk, controller) {
        try {
          const bytes = toUint8Array(chunk);
          const out = bridge.write(id, bytes);
          if (out.byteLength > 0) {
            controller.enqueue(out);
          }
        } catch (err) {
          abortHandle();
          throw err;
        }
      },
      flush(controller) {
        if (closed) return;
        closed = true;
        const out = bridge.finish(id);
        if (out.byteLength > 0) {
          controller.enqueue(out);
        }
      },
      cancel() {
        abortHandle();
      },
    });
  }

  class CompressionStream {
    #ts;

    constructor(format) {
      if (__ibex_argc() < 1) {
        throw new TypeError("Failed to construct 'CompressionStream': 1 argument required.");
      }
      this.#ts = createCodecTransform(true, format, "CompressionStream");
    }

    get readable() {
      return this.#ts.readable;
    }

    get writable() {
      return this.#ts.writable;
    }

    get [Symbol.toStringTag]() {
      return "CompressionStream";
    }
  }

  class DecompressionStream {
    #ts;

    constructor(format) {
      if (__ibex_argc() < 1) {
        throw new TypeError("Failed to construct 'DecompressionStream': 1 argument required.");
      }
      this.#ts = createCodecTransform(false, format, "DecompressionStream");
    }

    get readable() {
      return this.#ts.readable;
    }

    get writable() {
      return this.#ts.writable;
    }

    get [Symbol.toStringTag]() {
      return "DecompressionStream";
    }
  }

  globalThis.CompressionStream = CompressionStream;
  globalThis.DecompressionStream = DecompressionStream;

  return { CompressionStream, DecompressionStream };
}
