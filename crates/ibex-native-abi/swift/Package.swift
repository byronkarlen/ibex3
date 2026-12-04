// swift-tools-version: 6.0
// Swift 6 support runtime for ibex-native-abi (LLP 0011).
// Zero Objective-C++, zero per-module Rust glue, strict concurrency enabled.
import PackageDescription

let package = Package(
    name: "IbexNativeABI",
    platforms: [
        .iOS(.v16),
        .macOS(.v13),
    ],
    products: [
        .library(name: "IbexNativeABI", targets: ["IbexNativeABI"]),
    ],
    targets: [
        .target(
            name: "CIbexNativeABI",
            path: "Sources/CIbexNativeABI",
            publicHeadersPath: "include"
        ),
        .target(
            name: "IbexNativeABI",
            dependencies: ["CIbexNativeABI"],
            path: "Sources/IbexNativeABI",
            swiftSettings: [
                .swiftLanguageMode(.v6),
            ]
        ),
    ]
)
