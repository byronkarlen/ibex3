/* Zero-copy C-ABI seam for Swift (iOS/macOS) and Kotlin/JNI (Android) over ibex-seam.
 * See LLP 0007: Universal Cross-Language Data Seam.
 */
#ifndef IBEX_SEAM_H
#define IBEX_SEAM_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct IbexSharedBytes IbexSharedBytes;
typedef struct IbexTypedSlab IbexTypedSlab;
typedef struct IbexPublishedFrame IbexPublishedFrame;

enum {
    IBEX_SLAB_FLAG_ASCII_ONLY = 1u << 0,
    IBEX_SLAB_FLAG_STRING_OFFSETS_UTF16_CU = 1u << 1,
    IBEX_SLAB_FLAG_HAS_NULL_MASK = 1u << 2,
};

typedef struct IbexSlabHeader {
    uint64_t schema_id;
    uint64_t slab_id;
    uint32_t row_count;
    uint32_t row_stride;
    uint32_t flags;
    uint32_t string_pool_len;
    uint32_t string_pool_utf16_len;
    uint64_t total_bytes;
} IbexSlabHeader;

typedef struct IbexRowMeta {
    uint64_t key_hash;
    uint64_t row_rev;
    uint32_t flags;
    uint32_t reserved;
} IbexRowMeta;

/* SharedBytes */
IbexSharedBytes *ibex_bytes_retain(const IbexSharedBytes *h);
void ibex_bytes_release(IbexSharedBytes *h);
const uint8_t *ibex_bytes_ptr(const IbexSharedBytes *h);
size_t ibex_bytes_len(const IbexSharedBytes *h);

/* TypedSlab */
IbexTypedSlab *ibex_slab_from_bytes(const IbexSharedBytes *bytes, size_t max_bytes);
IbexTypedSlab *ibex_slab_retain(const IbexTypedSlab *h);
void ibex_slab_release(IbexTypedSlab *h);
const uint8_t *ibex_slab_bytes_ptr(const IbexTypedSlab *h);
size_t ibex_slab_bytes_len(const IbexTypedSlab *h);
const uint8_t *ibex_slab_string_pool_ptr(const IbexTypedSlab *h);
size_t ibex_slab_string_pool_len(const IbexTypedSlab *h);
uint8_t ibex_slab_header(const IbexTypedSlab *h, IbexSlabHeader *out);
uint8_t ibex_slab_row_meta(const IbexTypedSlab *h, size_t index, IbexRowMeta *out);

/* PublishedFrame */
IbexPublishedFrame *ibex_frame_retain(const IbexPublishedFrame *h);
void ibex_frame_release(IbexPublishedFrame *h);
const uint8_t *ibex_frame_ptr(const IbexPublishedFrame *h);
size_t ibex_frame_byte_len(const IbexPublishedFrame *h);
size_t ibex_frame_used_elems(const IbexPublishedFrame *h);
uint16_t ibex_frame_elem_kind(const IbexPublishedFrame *h);

#ifdef __cplusplus
}
#endif

#endif /* IBEX_SEAM_H */
