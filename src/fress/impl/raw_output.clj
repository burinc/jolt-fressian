(ns fress.impl.raw-output
  "Ported from upstream's fress.impl.raw-output.

  Upstream's `>>>` macro is NOT a real unsigned shift — it's
  `Math.floor(a / 2^b)`, which upstream uses because it is exactly equal to a
  true arithmetic (sign-extending) right shift for ANY integer, positive or
  negative (floor-division by a power of two rounds toward -infinity, which is
  what two's-complement arithmetic shift does bit-for-bit) — unlike JS's real
  `>>>`/`<<` operators, which only behave correctly within 32 bits. That
  identity means it translates directly to plain `bit-shift-right`, which jolt
  (backed by Chez's native arbitrary-precision integers, not float64) computes
  exactly, at any width. `<<` is a straight `bit-shift-left`.

  Upstream reinterprets a float32/float64's bits by aliasing a typed array's
  backing ArrayBuffer through Int8Array/Float32Array/Float64Array views —
  this port uses Double/doubleToRawLongBits and Float/floatToRawIntBits
  directly. Since every multi-byte value here is written/read in explicit
  big-endian order, there is no separate little/big-endian branch to carry
  over — this port is big-endian by construction, with no isBigEndian check
  needed at all."
  (:require [fress.impl.adler32 :as adler]
            [fress.impl.buffer :as buf]))

(defprotocol IRawOutput
  (getByte [this index])
  (getBytesWritten [this])
  (writeRawByte [this b])
  (writeRawBytes [this bytes] [this bs off len])
  (writeRawInt16 [this i])
  (writeRawInt24 [this i])
  (writeRawInt32 [this i])
  (writeRawInt40 [this i])
  (writeRawInt48 [this i])
  (writeRawInt64 [this i])
  (writeRawFloat [this f])
  (writeRawDouble [this d])
  (getChecksum [this])
  (reset [this]))

(defn- double->bits
  "IEEE-754 bit pattern of a double, as a signed 64-bit long."
  ^long [d]
  (Double/doubleToRawLongBits (double d)))

(defn- float->bits
  "IEEE-754 bit pattern of a float, as a signed 32-bit int."
  ^long [f]
  (Float/floatToRawIntBits (float f)))

(defn- write-msb-bytes-proto!
  "Fallback: write the low nbytes of v through IRawOutput, MSB first."
  [rawout v nbytes]
  (loop [shift (* 8 (dec nbytes))]
    (when (>= shift 0)
      (writeRawByte rawout (bit-and (bit-shift-right v shift) 0xFF))
      (recur (- shift 8)))))

(declare write-byte! write-bytes! write-int16! write-int24! write-int32!
         write-int40! write-int48! write-int64! write-float! write-double!)

(deftype RawOutput [out checksum ^boolean bos?]
  IRawOutput
  (getChecksum [_this] (if (nil? checksum) 0 @checksum))

  (reset [_this]
    (buf/reset out)
    (when checksum (adler/reset checksum)))

  (getByte [_this index] (buf/getByte out index))

  (getBytesWritten [_this]
    (if bos?
      (.-bytesWritten ^fress.impl.buffer.BytesOutputStream out)
      (buf/getBytesWritten out)))

  (writeRawByte [this b] (write-byte! this b))

  (writeRawBytes [this bytes] (write-bytes! this bytes 0 (alength ^bytes bytes)))

  (writeRawBytes [this bytes offset length] (write-bytes! this bytes offset length))

  (writeRawInt16 [this i] (write-int16! this i))
  (writeRawInt24 [this i] (write-int24! this i))
  (writeRawInt32 [this i] (write-int32! this i))
  (writeRawInt40 [this i] (write-int40! this i))
  (writeRawInt48 [this i] (write-int48! this i))
  (writeRawInt64 [this i] (write-int64! this i))

  (writeRawFloat [this f] (write-float! this f))
  (writeRawDouble [this d] (write-double! this d)))

(defn bytes-written
  ^long [raw]
  (if (instance? RawOutput raw)
    (let [^RawOutput r raw]
      (if (.-bos? r)
        (.-bytesWritten ^fress.impl.buffer.BytesOutputStream (.-out r))
        (buf/getBytesWritten (.-out r))))
    (getBytesWritten raw)))

(defn get-checksum
  ^long [raw]
  (if (instance? RawOutput raw)
    (let [c (.-checksum ^RawOutput raw)]
      (if (nil? c) 0 @c))
    (getChecksum raw)))

(defn write-byte!
  [raw b]
  (if (instance? RawOutput raw)
    (let [^RawOutput r raw
          out (.-out r)
          checksum (.-checksum r)]
      (if (.-bos? r)
        (buf/bos-write-byte! out b)
        (buf/writeByte out b))
      (when checksum (adler/update-byte! checksum b)))
    (writeRawByte raw b)))

(defn write-bytes!
  [raw ^bytes bs off len]
  (if (instance? RawOutput raw)
    (let [^RawOutput r raw
          out (.-out r)
          checksum (.-checksum r)]
      (if (.-bos? r)
        (buf/bos-write-bytes! out bs off len)
        (buf/writeBytes out bs off len))
      (when checksum (adler/update-bytes! checksum bs off len)))
    (writeRawBytes raw bs off len)))

(defn write-int16!
  [raw i]
  (if (and (instance? RawOutput raw) (.-bos? ^RawOutput raw))
    (let [^RawOutput r raw
          ^fress.impl.buffer.BytesOutputStream bos (.-out r)
          checksum (.-checksum r)
          pos (.-bytesWritten bos)]
      (buf/bos-write-2! bos
                        (bit-and (bit-shift-right i 8) 0xFF)
                        (bit-and i 0xFF))
      (when checksum (adler/update-bytes! checksum (.-arr bos) pos 2)))
    (write-msb-bytes-proto! raw i 2)))

(defn write-int24!
  [raw i]
  (if (and (instance? RawOutput raw) (.-bos? ^RawOutput raw))
    (let [^RawOutput r raw
          ^fress.impl.buffer.BytesOutputStream bos (.-out r)
          checksum (.-checksum r)
          pos (.-bytesWritten bos)]
      (buf/bos-write-3! bos
                        (bit-and (bit-shift-right i 16) 0xFF)
                        (bit-and (bit-shift-right i 8) 0xFF)
                        (bit-and i 0xFF))
      (when checksum (adler/update-bytes! checksum (.-arr bos) pos 3)))
    (write-msb-bytes-proto! raw i 3)))

(defn write-int32!
  [raw i]
  (if (and (instance? RawOutput raw) (.-bos? ^RawOutput raw))
    (let [^RawOutput r raw
          ^fress.impl.buffer.BytesOutputStream bos (.-out r)
          checksum (.-checksum r)
          pos (.-bytesWritten bos)]
      (buf/bos-write-4! bos
                        (bit-and (bit-shift-right i 24) 0xFF)
                        (bit-and (bit-shift-right i 16) 0xFF)
                        (bit-and (bit-shift-right i 8) 0xFF)
                        (bit-and i 0xFF))
      (when checksum (adler/update-bytes! checksum (.-arr bos) pos 4)))
    (write-msb-bytes-proto! raw i 4)))

(defn write-int40!
  [raw i]
  (if (and (instance? RawOutput raw) (.-bos? ^RawOutput raw))
    (let [^RawOutput r raw
          ^fress.impl.buffer.BytesOutputStream bos (.-out r)
          checksum (.-checksum r)
          pos (.-bytesWritten bos)]
      (buf/bos-write-5! bos
                        (bit-and (bit-shift-right i 32) 0xFF)
                        (bit-and (bit-shift-right i 24) 0xFF)
                        (bit-and (bit-shift-right i 16) 0xFF)
                        (bit-and (bit-shift-right i 8) 0xFF)
                        (bit-and i 0xFF))
      (when checksum (adler/update-bytes! checksum (.-arr bos) pos 5)))
    (write-msb-bytes-proto! raw i 5)))

(defn write-int48!
  [raw i]
  (if (and (instance? RawOutput raw) (.-bos? ^RawOutput raw))
    (let [^RawOutput r raw
          ^fress.impl.buffer.BytesOutputStream bos (.-out r)
          checksum (.-checksum r)
          pos (.-bytesWritten bos)]
      (buf/bos-write-6! bos
                        (bit-and (bit-shift-right i 40) 0xFF)
                        (bit-and (bit-shift-right i 32) 0xFF)
                        (bit-and (bit-shift-right i 24) 0xFF)
                        (bit-and (bit-shift-right i 16) 0xFF)
                        (bit-and (bit-shift-right i 8) 0xFF)
                        (bit-and i 0xFF))
      (when checksum (adler/update-bytes! checksum (.-arr bos) pos 6)))
    (write-msb-bytes-proto! raw i 6)))

(defn write-int64!
  [raw i]
  (if (and (instance? RawOutput raw) (.-bos? ^RawOutput raw))
    (let [^RawOutput r raw
          ^fress.impl.buffer.BytesOutputStream bos (.-out r)
          checksum (.-checksum r)
          pos (.-bytesWritten bos)]
      (buf/bos-write-8! bos
                        (bit-and (bit-shift-right i 56) 0xFF)
                        (bit-and (bit-shift-right i 48) 0xFF)
                        (bit-and (bit-shift-right i 40) 0xFF)
                        (bit-and (bit-shift-right i 32) 0xFF)
                        (bit-and (bit-shift-right i 24) 0xFF)
                        (bit-and (bit-shift-right i 16) 0xFF)
                        (bit-and (bit-shift-right i 8) 0xFF)
                        (bit-and i 0xFF))
      (when checksum (adler/update-bytes! checksum (.-arr bos) pos 8)))
    (write-msb-bytes-proto! raw i 8)))

(defn write-float!
  [raw f]
  (write-int32! raw (float->bits f)))

(defn write-double!
  [raw d]
  (write-int64! raw (double->bits d)))

(defn raw-output
  ([] (raw-output nil))
  ([out] (raw-output out {}))
  ([out {:keys [offset checksum?]}]
   (let [out (buf/writable-buffer out offset)
         checksum (when checksum? (adler/adler32))]
     (RawOutput. out checksum (instance? fress.impl.buffer.BytesOutputStream out)))))
