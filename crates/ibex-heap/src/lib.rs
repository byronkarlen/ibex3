//! iOS-safe contiguous `cage_base + offset32` heap, STW generational GC, >16 KiB external
//! payloads, and `HostArena` copy-on-promotion.
//!
//! @ref LLP 0001#32-ios-safe-heap-cage-and-stop-the-world-generational-gc — cage & generational GC
