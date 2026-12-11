(ns fress.impl.buffer
  "Byte-buffer plumbing for the reader/writer, ported from upstream's
  fress.impl.buffer (which is built entirely on JS typed arrays over an
  ArrayBuffer) onto jolt byte-arrays.

  Two things upstream's JS version needs that this port doesn't:
    - A 'BufferReader' with pointer-arithmetic-free zero-copy slices: jolt (like
      the JVM) has no zero-copy view over a byte-array, so readSignedBytes /
      getBytes return a fresh copy — the same tradeoff jolt's own
      java.nio.ByteBuffer/slice already makes, and equally harmless here since
      every caller either decodes the copy into a string/number or hands it
      straight back to the app.
    - BytesOutputStream's growth strategy: upstream grows a plain JS array via
      .push (JS arrays are dynamic). jolt byte-arrays are fixed-size, so growth
      here re-allocates and bulk-copies (System/arraycopy) on overflow, doubling
      capacity — the same algorithm the real org.fressian.impl.BytesOutputStream
      uses on the JVM."
  (:import [java.nio ByteBuffer]
           [java.nio.charset StandardCharsets]))

(defprotocol IBuffer
  (getByte [this index])
  (getBytes [this off length])
  (reset [this]))

(defprotocol IBufferReader
  (getBytesRead [this])
  (notifyBytesRead [this count])
  (readUnsignedByte [this])
  (readSignedByte [this])
  (readUnsignedBytes [this length] "unsigned byte values 0..255, as an int-array copy")
  (readSignedBytes [this length] "signed byte-array copy"))

(defprotocol IBufferWriter
  (getFreeCapacity [this] "remaining free bytes to write")
  (room? [this length])
  (getBytesWritten [this])
  (writeByte [this byte])
  (writeBytes [this bytes] [this bytes offset length])
  (notifyBytesWritten [this count]))

(defprotocol IStreamingWriter
  (toByteArray [this] "byte-array copy of current buffer contents. does not close.")
  (flushTo [this out] [this out offset]
    "write bytes into an externally provided byte-array at the given offset"))

(defprotocol IFastReader
  (fastReadU8 [this])
  (fastReadU16 [this])
  (fastReadU24 [this])
  (fastReadU32 [this])
  (fastReadU40 [this])
  (fastReadU48 [this])
  (fastReadI64 [this])
  (fastReadDouble [this])
  (fastReadBytes [this length])
  (fastReadUtf8 [this length])
  (fastReadDoubleArray [this length fallback-fn])
  (fastReadUuid [this]))

(defprotocol IFastWriter
  (fastWriteByte [this b])
  (fastWriteBytes [this bs off len])
  (fastWrite2 [this b0 b1])
  (fastWrite3 [this b0 b1 b2])
  (fastWriteI16 [this i])
  (fastWriteI24 [this i])
  (fastWriteI32 [this i])
  (fastWriteI40 [this i])
  (fastWriteI48 [this i])
  (fastWriteI64 [this i])
  (fastWriteTagI16 [this tag u])
  (fastWriteTagI24 [this tag u])
  (fastWriteTagI32 [this tag u])
  (fastWriteTagI40 [this tag u])
  (fastWriteTagI48 [this tag u])
  (fastWriteTagI64 [this tag i])
  (fastWriteDouble [this d])
  (fastWriteDoubleArray [this a])
  (fastWriteUuid [this msb lsb])
  (fastWriteString [this s]))

(defn- ascii-slice?
  [^bytes backing p len]
  (cond
    (== len 1) (>= (aget backing p) 0)
    (== len 2) (>= (bit-or (aget backing p) (aget backing (+ p 1))) 0)
    (== len 3) (>= (bit-or (bit-or (aget backing p) (aget backing (+ p 1)))
                           (aget backing (+ p 2))) 0)
    (== len 4) (>= (bit-or (bit-or (aget backing p) (aget backing (+ p 1)))
                           (bit-or (aget backing (+ p 2)) (aget backing (+ p 3)))) 0)
    (== len 5) (>= (bit-or (bit-or (bit-or (aget backing p) (aget backing (+ p 1)))
                                   (bit-or (aget backing (+ p 2)) (aget backing (+ p 3))))
                           (aget backing (+ p 4))) 0)
    (== len 6) (>= (bit-or (bit-or (bit-or (aget backing p) (aget backing (+ p 1)))
                                   (bit-or (aget backing (+ p 2)) (aget backing (+ p 3))))
                           (bit-or (aget backing (+ p 4)) (aget backing (+ p 5)))) 0)
    (== len 7) (>= (bit-or (bit-or (bit-or (aget backing p) (aget backing (+ p 1)))
                                   (bit-or (aget backing (+ p 2)) (aget backing (+ p 3))))
                           (bit-or (bit-or (aget backing (+ p 4)) (aget backing (+ p 5)))
                                   (aget backing (+ p 6)))) 0)
    :else
    (let [end (+ p len)]
      (loop [i p acc 0]
        (if (< i end)
          (recur (inc i) (bit-or acc (aget backing i)))
          (>= acc 0))))))

(deftype BufferReader [^bytes backing ^long backing-offset ^long end
                       ^:unsynchronized-mutable ^long pos
                       ^:unsynchronized-mutable bb]
  IBuffer
  (reset [_this] (set! pos backing-offset))
  (getByte [_this index] (let [^bytes b backing] (aget b (+ backing-offset index))))
  (getBytes [_this off length]
    (let [start (+ backing-offset off)]
      (java.util.Arrays/copyOfRange backing start (+ start length))))

  IBufferReader
  (getBytesRead [_this] (- pos backing-offset))
  (notifyBytesRead [_this n] (set! pos (+ pos n)))
  (readUnsignedByte [_this]
    (let [p pos]
      (when (>= p end) (throw (ex-info "EOF" {})))
      (set! pos (inc p))
      (let [^bytes b backing]
        (bit-and (aget b p) 0xFF))))
  (readSignedByte [_this]
    (let [p pos]
      (when (>= p end) (throw (ex-info "EOF" {})))
      (set! pos (inc p))
      (let [^bytes b backing]
        (aget b p))))
  (readSignedBytes [_this length]
    (let [p pos
          next-pos (+ p length)
          out (java.util.Arrays/copyOfRange backing p next-pos)]
      (set! pos next-pos)
      out))
  (readUnsignedBytes [_this length]
    (let [p pos
          ^bytes b backing
          ^ints out (int-array length)]
      (loop [i 0]
        (when (< i length)
          (aset out i (bit-and (aget b (+ p i)) 0xFF))
          (recur (inc i))))
      (set! pos (+ p length))
      out))

  IFastReader
  (fastReadU8 [_this]
    (let [p pos]
      (when (>= p end) (throw (ex-info "EOF" {})))
      (set! pos (inc p))
      (let [^bytes b backing]
        (bit-and (aget b p) 0xFF))))

  (fastReadU16 [_this]
    (let [p pos
          np (+ p 2)]
      (when (> np end) (throw (ex-info "EOF" {})))
      (set! pos np)
      (let [^bytes b backing]
        (+ (* (bit-and (aget b p) 0xFF) 256)
           (bit-and (aget b (+ p 1)) 0xFF)))))

  (fastReadU24 [_this]
    (let [p pos
          np (+ p 3)]
      (when (> np end) (throw (ex-info "EOF" {})))
      (set! pos np)
      (let [^bytes b backing]
        (+ (* (bit-and (aget b p) 0xFF) 65536)
           (* (bit-and (aget b (+ p 1)) 0xFF) 256)
           (bit-and (aget b (+ p 2)) 0xFF)))))

  (fastReadU32 [_this]
    (let [p pos
          np (+ p 4)]
      (when (> np end) (throw (ex-info "EOF" {})))
      (set! pos np)
      (let [^bytes b backing]
        (+ (* (bit-and (aget b p) 0xFF) 16777216)
           (* (bit-and (aget b (+ p 1)) 0xFF) 65536)
           (* (bit-and (aget b (+ p 2)) 0xFF) 256)
           (bit-and (aget b (+ p 3)) 0xFF)))))

  (fastReadU40 [_this]
    (let [p pos
          np (+ p 5)]
      (when (> np end) (throw (ex-info "EOF" {})))
      (set! pos np)
      (let [^bytes b backing]
        (+ (* (bit-and (aget b p) 0xFF) 4294967296)
           (* (bit-and (aget b (+ p 1)) 0xFF) 16777216)
           (* (bit-and (aget b (+ p 2)) 0xFF) 65536)
           (* (bit-and (aget b (+ p 3)) 0xFF) 256)
           (bit-and (aget b (+ p 4)) 0xFF)))))

  (fastReadU48 [_this]
    (let [p pos
          np (+ p 6)]
      (when (> np end) (throw (ex-info "EOF" {})))
      (set! pos np)
      (let [^bytes b backing]
        (+ (* (bit-and (aget b p) 0xFF) 1099511627776)
           (* (bit-and (aget b (+ p 1)) 0xFF) 4294967296)
           (* (bit-and (aget b (+ p 2)) 0xFF) 16777216)
           (* (bit-and (aget b (+ p 3)) 0xFF) 65536)
           (* (bit-and (aget b (+ p 4)) 0xFF) 256)
           (bit-and (aget b (+ p 5)) 0xFF)))))

  (fastReadI64 [_this]
    (let [p pos
          np (+ p 8)]
      (when (> np end) (throw (ex-info "EOF" {})))
      (set! pos np)
      (let [^ByteBuffer buf (or bb (let [nb (ByteBuffer/wrap backing)]
                                     (set! bb nb)
                                     nb))]
        (.getLong buf p))))

  (fastReadDouble [_this]
    (let [p pos
          np (+ p 8)]
      (when (> np end) (throw (ex-info "EOF" {})))
      (set! pos np)
      (let [^ByteBuffer buf (or bb (let [nb (ByteBuffer/wrap backing)]
                                     (set! bb nb)
                                     nb))]
        (.getDouble buf p))))

  (fastReadBytes [_this length]
    (let [p pos
          np (+ p length)]
      (when (> np end) (throw (ex-info "EOF" {})))
      (set! pos np)
      (java.util.Arrays/copyOfRange backing p np)))

  (fastReadUtf8 [_this length]
    (let [p pos
          np (+ p length)]
      (when (> np end) (throw (ex-info "EOF" {})))
      (set! pos np)
      (if (zero? length)
        ""
        (let [^bytes b backing]
          (if (and (<= length 32) (ascii-slice? b p length))
            (String. b 0 p length)
            (String. b p length StandardCharsets/UTF_8))))))

  (fastReadDoubleArray [_this length fallback-fn]
    (let [^doubles out (double-array length)]
      (when (pos? length)
        (let [^bytes b backing
              ^ByteBuffer buf (or bb (let [nb (ByteBuffer/wrap backing)]
                                       (set! bb nb)
                                       nb))
              e end]
          (loop [i 0 p pos]
            (if (< i length)
              (do
                (when (>= p e)
                  (set! pos p)
                  (throw (ex-info "EOF" {})))
                (let [code (aget b p)]
                  (cond
                    (== code -6) ; 0xFA codes/DOUBLE
                    (let [np (+ p 9)]
                      (when (> np e)
                        (set! pos p)
                        (throw (ex-info "EOF" {})))
                      (aset out i (.getDouble buf (+ p 1)))
                      (recur (inc i) np))

                    (== code -5) ; 0xFB codes/DOUBLE_0
                    (do (aset out i 0.0)
                        (recur (inc i) (inc p)))

                    (== code -4) ; 0xFC codes/DOUBLE_1
                    (do (aset out i 1.0)
                        (recur (inc i) (inc p)))

                    :else
                    (do
                      (set! pos (inc p))
                      (aset out i (double (fallback-fn (bit-and code 0xFF))))
                      (recur (inc i) pos)))))
              (set! pos p)))))
      out))

  (fastReadUuid [_this]
    (let [p pos
          np (+ p 18)]
      (if (<= np end)
        (let [^bytes b backing]
          (if (and (== (aget b p) -39) ; 0xD9 codes/BYTES
                   (== (aget b (+ p 1)) 16))
            (let [^ByteBuffer buf (or bb (let [nb (ByteBuffer/wrap backing)]
                                           (set! bb nb)
                                           nb))]
              (set! pos np)
              (java.util.UUID. (.getLong buf (+ p 2)) (.getLong buf (+ p 10))))
            nil))
        nil))))

(defn make-buffer-reader
  ^BufferReader [^bytes backing ^long off]
  (BufferReader. backing off (alength backing) off nil))

(defn br-read-u8! ^long [^BufferReader br] (fastReadU8 br))
(defn br-read-u16! ^long [^BufferReader br] (fastReadU16 br))
(defn br-read-u24! ^long [^BufferReader br] (fastReadU24 br))
(defn br-read-u32! ^long [^BufferReader br] (fastReadU32 br))
(defn br-read-u40! ^long [^BufferReader br] (fastReadU40 br))
(defn br-read-u48! ^long [^BufferReader br] (fastReadU48 br))
(defn br-read-i64! ^long [^BufferReader br] (fastReadI64 br))
(defn br-read-double! ^double [^BufferReader br] (fastReadDouble br))
(defn br-read-bytes! ^bytes [^BufferReader br length] (fastReadBytes br length))
(defn br-read-utf8! ^String [^BufferReader br length] (fastReadUtf8 br length))

(defn- write-u32-at!
  [^bytes a pos u]
  (let [b0 (quot u 16777216)
        b1 (bit-and (quot u 65536) 0xFF)
        b2 (bit-and (quot u 256) 0xFF)
        b3 (bit-and u 0xFF)]
    (aset a pos (if (< b0 128) b0 (- b0 256)))
    (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
    (aset a (+ pos 2) (if (< b2 128) b2 (- b2 256)))
    (aset a (+ pos 3) (if (< b3 128) b3 (- b3 256)))))

(declare bos-grow!)

(deftype BytesOutputStream [^:unsynchronized-mutable ^bytes arr
                            ^:unsynchronized-mutable ^long cap
                            ^:unsynchronized-mutable ^long bytesWritten
                            ^:unsynchronized-mutable bb]
  clojure.lang.IDeref
  (deref [this] (toByteArray this))

  IBuffer
  (reset [_this] (set! bytesWritten 0))

  IStreamingWriter
  (flushTo [this buf] (flushTo this buf 0))
  (flushTo [_this buf ptr] (System/arraycopy arr 0 buf ptr bytesWritten))
  (toByteArray [_this]
    (if (== bytesWritten cap)
      arr
      (java.util.Arrays/copyOf arr bytesWritten)))

  IBufferWriter
  (room? [_this _length] true)
  (getBytesWritten [_this] bytesWritten)
  (notifyBytesWritten [_this n] (set! bytesWritten (+ bytesWritten n)))
  (writeByte [this b]
    (let [pos bytesWritten
          needed (inc pos)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)]
      (aset a pos (if (< b 128) b (- b 256)))
      (set! bytesWritten needed)))
  (writeBytes [this bytes] (writeBytes this bytes 0 (alength bytes)))
  (writeBytes [this bytes offset length]
    (let [pos bytesWritten
          needed (+ pos length)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)]
      (System/arraycopy bytes offset a pos length)
      (set! bytesWritten needed)))

  IFastWriter
  (fastWriteByte [this b]
    (let [pos bytesWritten
          needed (inc pos)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)]
      (aset a pos (if (< b 128) b (- b 256)))
      (set! bytesWritten needed)))

  (fastWriteBytes [this bs off len]
    (let [pos bytesWritten
          needed (+ pos len)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)]
      (System/arraycopy bs off a pos len)
      (set! bytesWritten needed)))

  (fastWrite2 [this b0 b1]
    (let [pos bytesWritten
          needed (+ pos 2)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)]
      (aset a pos (if (< b0 128) b0 (- b0 256)))
      (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
      (set! bytesWritten needed)))

  (fastWrite3 [this b0 b1 b2]
    (let [pos bytesWritten
          needed (+ pos 3)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)]
      (aset a pos (if (< b0 128) b0 (- b0 256)))
      (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
      (aset a (+ pos 2) (if (< b2 128) b2 (- b2 256)))
      (set! bytesWritten needed)))

  (fastWriteI16 [this i]
    (let [pos bytesWritten
          needed (+ pos 2)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)
          u (bit-and i 0xFFFF)
          b0 (quot u 256)
          b1 (bit-and u 0xFF)]
      (aset a pos (if (< b0 128) b0 (- b0 256)))
      (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
      (set! bytesWritten needed)))

  (fastWriteI24 [this i]
    (let [pos bytesWritten
          needed (+ pos 3)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)
          u (bit-and i 0xFFFFFF)
          b0 (quot u 65536)
          b1 (bit-and (quot u 256) 0xFF)
          b2 (bit-and u 0xFF)]
      (aset a pos (if (< b0 128) b0 (- b0 256)))
      (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
      (aset a (+ pos 2) (if (< b2 128) b2 (- b2 256)))
      (set! bytesWritten needed)))

  (fastWriteI32 [this i]
    (let [pos bytesWritten
          needed (+ pos 4)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)]
      (write-u32-at! a pos (bit-and i 0xFFFFFFFF))
      (set! bytesWritten needed)))

  (fastWriteI40 [this i]
    (let [pos bytesWritten
          needed (+ pos 5)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)
          u (bit-and i 0xFFFFFFFFFF)
          b0 (quot u 4294967296)]
      (aset a pos (if (< b0 128) b0 (- b0 256)))
      (write-u32-at! a (+ pos 1) (bit-and u 0xFFFFFFFF))
      (set! bytesWritten needed)))

  (fastWriteI48 [this i]
    (let [pos bytesWritten
          needed (+ pos 6)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)
          u (bit-and i 0xFFFFFFFFFFFF)
          hi (quot u 4294967296)
          b0 (quot hi 256)
          b1 (bit-and hi 0xFF)]
      (aset a pos (if (< b0 128) b0 (- b0 256)))
      (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
      (write-u32-at! a (+ pos 2) (bit-and u 0xFFFFFFFF))
      (set! bytesWritten needed)))

  (fastWriteI64 [this i]
    (let [pos bytesWritten
          needed (+ pos 8)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)
          ^ByteBuffer buf (or bb (let [nb (ByteBuffer/wrap a)]
                                   (set! bb nb)
                                   nb))]
      (.putLong buf pos i)
      (set! bytesWritten needed)))

  (fastWriteTagI16 [this tag u]
    (let [pos bytesWritten
          needed (+ pos 3)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)
          b1 (quot u 256)
          b2 (bit-and u 0xFF)]
      (aset a pos (if (< tag 128) tag (- tag 256)))
      (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
      (aset a (+ pos 2) (if (< b2 128) b2 (- b2 256)))
      (set! bytesWritten needed)))

  (fastWriteTagI24 [this tag u]
    (let [pos bytesWritten
          needed (+ pos 4)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)
          b1 (quot u 65536)
          b2 (bit-and (quot u 256) 0xFF)
          b3 (bit-and u 0xFF)]
      (aset a pos (if (< tag 128) tag (- tag 256)))
      (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
      (aset a (+ pos 2) (if (< b2 128) b2 (- b2 256)))
      (aset a (+ pos 3) (if (< b3 128) b3 (- b3 256)))
      (set! bytesWritten needed)))

  (fastWriteTagI32 [this tag u]
    (let [pos bytesWritten
          needed (+ pos 5)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)]
      (aset a pos (if (< tag 128) tag (- tag 256)))
      (write-u32-at! a (+ pos 1) u)
      (set! bytesWritten needed)))

  (fastWriteTagI40 [this tag u]
    (let [pos bytesWritten
          needed (+ pos 6)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)
          b1 (quot u 4294967296)]
      (aset a pos (if (< tag 128) tag (- tag 256)))
      (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
      (write-u32-at! a (+ pos 2) (bit-and u 0xFFFFFFFF))
      (set! bytesWritten needed)))

  (fastWriteTagI48 [this tag u]
    (let [pos bytesWritten
          needed (+ pos 7)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)
          hi (quot u 4294967296)
          b1 (quot hi 256)
          b2 (bit-and hi 0xFF)]
      (aset a pos (if (< tag 128) tag (- tag 256)))
      (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
      (aset a (+ pos 2) (if (< b2 128) b2 (- b2 256)))
      (write-u32-at! a (+ pos 3) (bit-and u 0xFFFFFFFF))
      (set! bytesWritten needed)))

  (fastWriteTagI64 [this tag i]
    (let [pos bytesWritten
          needed (+ pos 9)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)
          ^ByteBuffer buf (or bb (let [nb (ByteBuffer/wrap a)]
                                   (set! bb nb)
                                   nb))]
      (aset a pos (if (< tag 128) tag (- tag 256)))
      (.putLong buf (+ pos 1) i)
      (set! bytesWritten needed)))

  (fastWriteDouble [this d]
    (cond
      (== d 0.0)
      (let [pos bytesWritten
            needed (inc pos)
            ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)]
        (aset a pos -5) ; 0xFB codes/DOUBLE_0
        (set! bytesWritten needed))

      (== d 1.0)
      (let [pos bytesWritten
            needed (inc pos)
            ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)]
        (aset a pos -4) ; 0xFC codes/DOUBLE_1
        (set! bytesWritten needed))

      :else
      (let [pos bytesWritten
            needed (+ pos 9)
            ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)
            ^ByteBuffer buf (or bb (let [nb (ByteBuffer/wrap a)]
                                     (set! bb nb)
                                     nb))]
        (aset a pos -6) ; 0xFA codes/DOUBLE
        (.putDouble buf (+ pos 1) (double d))
        (set! bytesWritten needed))))

  (fastWriteDoubleArray [this a]
    (let [^doubles ds a
          n (alength ds)]
      (when (pos? n)
        (let [pos bytesWritten
              needed (+ pos (* 9 n))
              ^bytes out (if (> needed cap) (bos-grow! this arr pos needed) arr)
              ^ByteBuffer buf (or bb (let [nb (ByteBuffer/wrap out)]
                                       (set! bb nb)
                                       nb))]
          (loop [i 0 p pos]
            (if (< i n)
              (let [d (aget ds i)]
                (cond
                  (== d 0.0)
                  (do (aset out p -5) (recur (inc i) (inc p)))

                  (== d 1.0)
                  (do (aset out p -4) (recur (inc i) (inc p)))

                  :else
                  (do (aset out p -6)
                      (.putDouble buf (+ p 1) d)
                      (recur (inc i) (+ p 9)))))
              (set! bytesWritten p)))))))

  (fastWriteUuid [this msb lsb]
    (let [pos bytesWritten
          needed (+ pos 19)
          ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)
          ^ByteBuffer buf (or bb (let [nb (ByteBuffer/wrap a)]
                                   (set! bb nb)
                                   nb))]
      (aset a pos -61) ; 0xC3 codes/_UUID
      (aset a (+ pos 1) -39) ; 0xD9 codes/BYTES
      (aset a (+ pos 2) 16)
      (.putLong buf (+ pos 3) msb)
      (.putLong buf (+ pos 11) lsb)
      (set! bytesWritten needed)))

  (fastWriteString [this s]
    (let [^String st s
          n (.length st)]
      (if (and (<= n 8)
               (let [pos bytesWritten
                     hdr (if (< n 8) 1 2)
                     needed (+ pos hdr n)
                     ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)
                     base (+ pos hdr)]
                 (if (< n 8)
                   (aset a pos (- (+ 0xDA n) 256))
                   (do
                     (aset a pos -29) ; 0xE3 codes/STRING
                     (aset a (+ pos 1) n)))
                 (loop [i 0]
                   (if (< i n)
                     (let [c (int (.charAt st i))]
                       (if (< c 128)
                         (do (aset a (+ base i) c)
                             (recur (inc i)))
                         false))
                     (do (set! bytesWritten needed)
                         true)))))
        true
        (let [^bytes bs (byte-array st)
              total (alength bs)]
          (if (<= total 65535)
            (let [pos bytesWritten
                  hdr (if (< total 8) 1 (if (<= total 63) 2 (if (<= total 4095) 3 4)))
                  needed (+ pos hdr total)
                  ^bytes a (if (> needed cap) (bos-grow! this arr pos needed) arr)]
              (cond
                (< total 8)
                (aset a pos (- (+ 0xDA total) 256))

                (<= total 63)
                (do
                  (aset a pos -29) ; 0xE3 codes/STRING
                  (aset a (+ pos 1) total))

                (<= total 4095)
                (let [lo (bit-and total 0xFF)
                      tag (+ 0x50 (quot (- total lo) 256))]
                  (aset a pos -29)
                  (aset a (+ pos 1) tag)
                  (aset a (+ pos 2) (if (< lo 128) lo (- lo 256))))

                :else
                (let [b1 (quot total 256)
                      b2 (bit-and total 0xFF)]
                  (aset a pos -29)
                  (aset a (+ pos 1) 0x68) ; INT_PACKED_3_ZERO
                  (aset a (+ pos 2) (if (< b1 128) b1 (- b1 256)))
                  (aset a (+ pos 3) (if (< b2 128) b2 (- b2 256)))))
              (System/arraycopy bs 0 a (+ pos hdr) total)
              (set! bytesWritten needed)
              true)
            false))))))

(defn- bos-grow!
  ^bytes [^BytesOutputStream bos ^bytes arr pos needed]
  (let [new-cap (max needed (* 2 (.-cap bos)))
        bigger (byte-array new-cap)]
    (System/arraycopy arr 0 bigger 0 pos)
    (set! (.-arr bos) bigger)
    (set! (.-cap bos) new-cap)
    (set! (.-bb bos) nil)
    bigger))

(defn bos-write-byte! [^BytesOutputStream bos b] (fastWriteByte bos b))
(defn bos-write-bytes! [^BytesOutputStream bos ^bytes bs off len] (fastWriteBytes bos bs off len))
(defn bos-write-2! [^BytesOutputStream bos b0 b1] (fastWrite2 bos b0 b1))
(defn bos-write-3! [^BytesOutputStream bos b0 b1 b2] (fastWrite3 bos b0 b1 b2))
(defn bos-write-i16! [^BytesOutputStream bos i] (fastWriteI16 bos i))
(defn bos-write-i24! [^BytesOutputStream bos i] (fastWriteI24 bos i))
(defn bos-write-i32! [^BytesOutputStream bos i] (fastWriteI32 bos i))
(defn bos-write-i40! [^BytesOutputStream bos i] (fastWriteI40 bos i))
(defn bos-write-i48! [^BytesOutputStream bos i] (fastWriteI48 bos i))
(defn bos-write-i64! [^BytesOutputStream bos i] (fastWriteI64 bos i))
(defn bos-write-tag-i16! [^BytesOutputStream bos tag u] (fastWriteTagI16 bos tag u))
(defn bos-write-tag-i24! [^BytesOutputStream bos tag u] (fastWriteTagI24 bos tag u))
(defn bos-write-tag-i32! [^BytesOutputStream bos tag u] (fastWriteTagI32 bos tag u))
(defn bos-write-tag-i40! [^BytesOutputStream bos tag u] (fastWriteTagI40 bos tag u))
(defn bos-write-tag-i48! [^BytesOutputStream bos tag u] (fastWriteTagI48 bos tag u))
(defn bos-write-tag-i64! [^BytesOutputStream bos tag i] (fastWriteTagI64 bos tag i))
(defn bos-write-double! [^BytesOutputStream bos d] (fastWriteDouble bos d))
(defn bos-write-double-array! [^BytesOutputStream bos ^doubles a] (fastWriteDoubleArray bos a))
(defn bos-write-uuid! [^BytesOutputStream bos msb lsb] (fastWriteUuid bos msb lsb))
(defn bos-write-string! [^BytesOutputStream bos ^String s] (fastWriteString bos s))

(defn bos-to-byte-array
  ^bytes [^BytesOutputStream bos]
  (let [arr (.-arr bos)
        n (.-bytesWritten bos)]
    (if (== n (.-cap bos))
      arr
      (java.util.Arrays/copyOf arr n))))

(defn byte-stream [] (BytesOutputStream. (byte-array 256) 256 0 nil))

(defn with-capacity [n]
  (let [c (max 1 (int n))]
    (BytesOutputStream. (byte-array c) c 0 nil)))

(deftype BufferWriter [^bytes backing ^long backing-offset ^:unsynchronized-mutable ^long bytesWritten]
  IBuffer
  (reset [_this] (set! bytesWritten 0))
  (getByte [_this index] (let [^bytes b backing] (aget b (+ backing-offset index))))
  (getBytes [_this offset length]
    (let [start (+ backing-offset offset)]
      (java.util.Arrays/copyOfRange backing start (+ start length))))
  IBufferWriter
  (getFreeCapacity [_this] (- (alength backing) backing-offset bytesWritten))
  (room? [this length] (<= length (getFreeCapacity this)))
  (getBytesWritten [_this] bytesWritten)
  (notifyBytesWritten [_this n] (set! bytesWritten (+ bytesWritten n)))
  (writeByte [this b]
    (let [idx (+ backing-offset bytesWritten)]
      (if (< idx (alength backing))
        (let [^bytes dst backing]
          (aset dst idx (if (< b 128) b (- b 256)))
          (set! bytesWritten (inc bytesWritten))
          this)
        (throw (ex-info "BufferWriter out of room" {})))))
  (writeBytes [this bytes] (writeBytes this bytes 0 (alength bytes)))
  (writeBytes [this bytes offset length]
    (let [idx (+ backing-offset bytesWritten)]
      (if (<= (+ idx length) (alength backing))
        (do (System/arraycopy bytes offset backing idx length)
            (set! bytesWritten (+ bytesWritten length))
            this)
        (throw (ex-info "BufferWriter out of room" {}))))))

(defn readable-buffer
  "Build a BufferReader over a collection of bytes."
  ([backing] (readable-buffer backing 0))
  ([backing backing-offset]
   (cond
     (bytes? backing)
     (let [off (long (or backing-offset 0))]
       (BufferReader. backing off (alength ^bytes backing) off nil))

     (satisfies? IBufferReader backing)
     backing

     (vector? backing)
     (readable-buffer (byte-array backing) backing-offset)

     (instance? BytesOutputStream backing)
     (readable-buffer (toByteArray backing) backing-offset)

     (instance? BufferWriter backing)
     (readable-buffer (.-backing ^BufferWriter backing) backing-offset)

     :else
     (throw
       (ex-info
         (str "invalid input type " (type backing) " passed to readable-buffer.\n"
              "Input must be a byte-array, vector, or IBufferWriter instance")
         {:backing backing})))))

(defn writable-buffer
  "Build a BufferWriter over a byte-array. If nil, returns a BytesOutputStream."
  ([] (writable-buffer nil nil))
  ([backing] (writable-buffer backing 0))
  ([backing backing-offset]
   (cond
     (nil? backing)
     (byte-stream)

     (satisfies? IBufferWriter backing)
     backing

     (bytes? backing)
     (BufferWriter. backing (long (or backing-offset 0)) 0)

     :else
     (throw
       (ex-info
         (str "invalid input type " (type backing) " passed to writable-buffer.\n"
              "Input must be a byte-array or nil")
         {:backing backing})))))
