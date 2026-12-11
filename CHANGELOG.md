# Changelog

All notable changes to this project are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Changed

- The writer and reader do less work per value. Internal paths skip the `IFressianWriter`, `IFressianReader` and `IHopMap` protocols and work on `BufferReader` and `BytesOutputStream` directly when no Adler-32 checksum is active. Integers are written by direct range checks, maps and sets are streamed without intermediate seqs, and lists, maps and sets are built through transients.
- `fress.api/write` and `fress.api/read` have direct non-varargs fast paths that skip the unused Adler-32 checksum unless `:footer?` is requested. Normalized handler tables are cached by `:handlers` identity.
- Floats and doubles are converted with `Double/doubleToRawLongBits` and the related bit ops instead of writing to and reading from native memory through `jolt.ffi`.
- Raw byte I/O, buffers and Adler-32 avoid per-byte protocol dispatch, and strings are decoded from the backing array without a copy.
- `:jolt/min-version` in `deps.edn` is 0.8.27, the oldest jolt release verified against the suite.

### Fixed

- The writer's fast path for built-in types applies only to exact concrete classes when user `:handlers` include a class key. The broader predicate branch had shadowed handlers for `PersistentTreeMap`, `PersistentTreeSet`, `MapEntry`, `SubVector`, `Date` subclasses and custom `deftype` collections.

## [0.1.1] - 2026-12-01

### Added

- A Fressian reader and writer for jolt, ported from [pkpkpk/fress](https://github.com/pkpkpk/fress) onto jolt's byte arrays and `jolt.ffi` instead of JavaScript typed arrays. It covers the byte-level foundation (codes, ranges, Adler-32, buffers, raw I/O), `util`, bigint and bigdec, the hop map and handler table, the writer, the reader and the public `fress.api` entry point.
- A test suite run with `jolt -M:test`, including golden byte vectors from a real JVM Fressian writer, and `bin/jvm-xcheck`, a byte-for-byte cross-check against the JVM implementation in both directions.
- A GitHub Actions workflow that runs the suite.

### Changed

- Handler lookup uses a map built alongside the ordered table instead of scanning the `[k v k v ...]` vector, which was most of a datahike commit's CPU on jolt. The first occurrence of a key still wins.
- `deps.edn` declares `:jolt/min-version "0.8.0"`, because `jolt.ffi/write` takes the value before the offset from jolt 0.8.0 on, and every call site is updated. An older jolt would write to the wrong place without saying so.

### Fixed

- A map read back with fewer than 16 flat key and value entries is an array map, as `clojure.data.fressian` returns, so it keeps its iteration order. It used to come back as a hash map.
