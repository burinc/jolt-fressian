(ns fress.impl.raw-input
  "Ported from upstream's fress.impl.raw-input.

  Upstream reconstructs 32/40/48/64-bit values via goog.math.Long because a JS
  `number` can't exactly hold anything past 2^53 — jolt (Chez-backed) has
  native arbitrary-precision integers, so this port just accumulates the bytes
  directly with no Long-emulation layer at all: read-unsigned-msb builds the
  N-byte value the same way any width does.

  readRawInt64 needs no separate sign-correction step, despite upstream
  getting a signed result there 'for free' from goog.math.Long always being a
  signed 64-bit container (readRawInt32/40/48 stay unsigned, matching
  upstream's explicit `.and L_U32_MAX_VALUE` masking): jolt's bit-shift-left,
  like real Clojure's, does not auto-promote a `long` on overflow —
  `(bit-shift-left 72057594037927935 8)` wraps to -256, matching raw 64-bit
  two's-complement arithmetic bit-for-bit — so accumulating all 8 bytes via
  plain bit-shift-left/+ already lands on the correctly-signed result the
  moment the top bit is shifted in. (A separate 'subtract 2^64 if the top bit
  is set' step would in fact be wrong here: `(bit-shift-left 1 63)` itself
  wraps to Long/MIN_VALUE, not +2^63, for the same reason — bitwise ops are
  fixed-width `long` ops in real Clojure, not bignum ops, and jolt matches
  that exactly, including the shift-amount-mod-64 JVM quirk.)

  Float/double decode uses Double/longBitsToDouble and Float/intBitsToFloat."
  (:require [fress.impl.adler32 :as adler]
            [fress.impl.buffer :as buf])
  (:import [java.nio.charset StandardCharsets]))

(defprotocol IRawInput
  (readRawByte [this])
  (readRawInt8 [this])
  (readRawInt16 [this])
  (readRawInt24 [this])
  (readRawInt32 [this])
  (readRawInt40 [this])
  (readRawInt48 [this])
  (readRawInt64 [this])
  (readRawFloat [this])
  (readRawDouble [this])
  (readFully [this length] "signed byte-array copy")
  (getBytesRead [this])
  (reset [this])
  (close [this] "throw EOF on any further reads, even if room")
  (validateChecksum [this]))

(defn- bits->double
  ^double [bits]
  (Double/longBitsToDouble bits))

(defn- bits->float
  ^double [bits]
  (Float/intBitsToFloat (unchecked-int bits)))

(defn- read-unsigned-msb-proto
  "Fallback: read nbytes through IRawInput, MSB first."
  [rawin nbytes]
  (loop [i 0 acc 0]
    (if (== i nbytes)
      acc
      (recur (inc i) (+ (bit-shift-left acc 8) (readRawByte rawin))))))

(declare read-byte! read-int16! read-int24! read-int32! read-int40! read-int48!
         read-int64! read-float! read-double! read-fully! validate-checksum!)

(deftype RawInput [in checksum ^boolean br?]
  IRawInput
  (getBytesRead [_this]
    (if br?
      (- (.-pos ^fress.impl.buffer.BufferReader in)
         (.-backing-offset ^fress.impl.buffer.BufferReader in))
      (buf/getBytesRead in)))

  (readRawByte [this] (read-byte! this))

  (readFully [this length] (read-fully! this length))

  (reset [_this]
    (buf/reset in)
    (when checksum (adler/reset checksum)))

  (close [_this] nil)

  (readRawInt8 [this] (read-byte! this))
  (readRawInt16 [this] (read-int16! this))
  (readRawInt24 [this] (read-int24! this))
  (readRawInt32 [this] (read-int32! this))
  (readRawInt40 [this] (read-int40! this))
  (readRawInt48 [this] (read-int48! this))
  (readRawInt64 [this] (read-int64! this))

  (readRawFloat [this] (read-float! this))
  (readRawDouble [this] (read-double! this))

  (validateChecksum [this] (validate-checksum! this)))

(defn bytes-read
  ^long [raw]
  (if (instance? RawInput raw)
    (let [^RawInput r raw]
      (if (.-br? r)
        (let [^fress.impl.buffer.BufferReader br (.-in r)]
          (- (.-pos br) (.-backing-offset br)))
        (buf/getBytesRead (.-in r))))
    (getBytesRead raw)))

(defn read-byte!
  ^long [raw]
  (if (instance? RawInput raw)
    (let [^RawInput r raw
          in (.-in r)
          checksum (.-checksum r)
          b (if (.-br? r)
              (buf/br-read-u8! in)
              (buf/readUnsignedByte in))]
      (when checksum (adler/update-byte! checksum b))
      b)
    (readRawByte raw)))

(defn read-int16!
  ^long [raw]
  (if (and (instance? RawInput raw) (.-br? ^RawInput raw))
    (let [^RawInput r raw
          ^fress.impl.buffer.BufferReader br (.-in r)
          checksum (.-checksum r)
          start (.-pos br)
          v (buf/br-read-u16! br)]
      (when checksum (adler/update-bytes! checksum (.-backing br) start 2))
      v)
    (read-unsigned-msb-proto raw 2)))

(defn read-int24!
  ^long [raw]
  (if (and (instance? RawInput raw) (.-br? ^RawInput raw))
    (let [^RawInput r raw
          ^fress.impl.buffer.BufferReader br (.-in r)
          checksum (.-checksum r)
          start (.-pos br)
          v (buf/br-read-u24! br)]
      (when checksum (adler/update-bytes! checksum (.-backing br) start 3))
      v)
    (read-unsigned-msb-proto raw 3)))

(defn read-int32!
  ^long [raw]
  (if (and (instance? RawInput raw) (.-br? ^RawInput raw))
    (let [^RawInput r raw
          ^fress.impl.buffer.BufferReader br (.-in r)
          checksum (.-checksum r)
          start (.-pos br)
          v (buf/br-read-u32! br)]
      (when checksum (adler/update-bytes! checksum (.-backing br) start 4))
      v)
    (read-unsigned-msb-proto raw 4)))

(defn read-int40!
  ^long [raw]
  (if (and (instance? RawInput raw) (.-br? ^RawInput raw))
    (let [^RawInput r raw
          ^fress.impl.buffer.BufferReader br (.-in r)
          checksum (.-checksum r)
          start (.-pos br)
          v (buf/br-read-u40! br)]
      (when checksum (adler/update-bytes! checksum (.-backing br) start 5))
      v)
    (read-unsigned-msb-proto raw 5)))

(defn read-int48!
  ^long [raw]
  (if (and (instance? RawInput raw) (.-br? ^RawInput raw))
    (let [^RawInput r raw
          ^fress.impl.buffer.BufferReader br (.-in r)
          checksum (.-checksum r)
          start (.-pos br)
          v (buf/br-read-u48! br)]
      (when checksum (adler/update-bytes! checksum (.-backing br) start 6))
      v)
    (read-unsigned-msb-proto raw 6)))

(defn read-int64!
  ^long [raw]
  (if (and (instance? RawInput raw) (.-br? ^RawInput raw))
    (let [^RawInput r raw
          ^fress.impl.buffer.BufferReader br (.-in r)
          checksum (.-checksum r)
          start (.-pos br)
          v (buf/br-read-i64! br)]
      (when checksum (adler/update-bytes! checksum (.-backing br) start 8))
      v)
    (read-unsigned-msb-proto raw 8)))

(defn read-float!
  [raw]
  (bits->float (read-int32! raw)))

(defn read-double!
  ^double [raw]
  (bits->double (read-int64! raw)))

(defn read-fully!
  ^bytes [raw length]
  (if (instance? RawInput raw)
    (let [^RawInput r raw
          in (.-in r)
          checksum (.-checksum r)
          bytes (if (.-br? r)
                  (buf/br-read-bytes! in length)
                  (buf/readSignedBytes in length))]
      (when checksum (adler/update-bytes! checksum bytes 0 length))
      bytes)
    (readFully raw length)))

(defn read-utf8!
  ^String [raw length]
  (if (and (instance? RawInput raw) (.-br? ^RawInput raw))
    (let [^RawInput r raw
          ^fress.impl.buffer.BufferReader br (.-in r)
          checksum (.-checksum r)
          start (.-pos br)
          s (buf/br-read-utf8! br length)]
      (when checksum (adler/update-bytes! checksum (.-backing br) start length))
      s)
    (String. ^bytes (read-fully! raw length) StandardCharsets/UTF_8)))

(defn validate-checksum!
  [raw]
  (if (instance? RawInput raw)
    (let [checksum (.-checksum ^RawInput raw)]
      (if (nil? checksum)
        (read-int32! raw)
        (let [calculated @checksum
              received (read-int32! raw)]
          (when (not= calculated received)
            (throw (ex-info (str "Invalid footer checksum, expected " calculated " got " received)
                             {:expected calculated :got received}))))))
    (validateChecksum raw)))

(defn raw-input
  ([in] (raw-input in 0))
  ([in start-index] (raw-input in start-index true))
  ([in start-index validate-adler?]
   (let [in (buf/readable-buffer in start-index)]
     (RawInput. in
                (when validate-adler? (adler/adler32))
                (instance? fress.impl.buffer.BufferReader in)))))
