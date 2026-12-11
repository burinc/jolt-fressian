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
  (:import [java.nio.charset StandardCharsets]))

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

(deftype BufferReader [^bytes backing ^long backing-offset ^long end ^:unsynchronized-mutable ^long pos]
  IBuffer
  (reset [this] (set! (.-pos this) backing-offset))
  (getByte [_this index] (aget backing (+ backing-offset index)))
  (getBytes [_this off length]
    (let [start (+ backing-offset off)]
      (java.util.Arrays/copyOfRange backing start (+ start length))))
  IBufferReader
  (getBytesRead [_this] (- pos backing-offset))
  (notifyBytesRead [this n] (set! (.-pos this) (+ pos n)))
  (readUnsignedByte [this]
    (when (>= pos end) (throw (ex-info "EOF" {})))
    (let [b (bit-and (aget backing pos) 0xFF)]
      (set! (.-pos this) (inc pos))
      b))
  (readSignedByte [this]
    (when (>= pos end) (throw (ex-info "EOF" {})))
    (let [b (aget backing pos)]
      (set! (.-pos this) (inc pos))
      b))
  (readSignedBytes [this length]
    (let [next-pos (+ pos length)
          out (java.util.Arrays/copyOfRange backing pos next-pos)]
      (set! (.-pos this) next-pos)
      out))
  (readUnsignedBytes [this length]
    (let [out (int-array length)]
      (dotimes [i length] (aset out i (bit-and (aget backing (+ pos i)) 0xFF)))
      (set! (.-pos this) (+ pos length))
      out)))

(defn br-read-u8!
  ^long [^BufferReader br]
  (let [p (.-pos br)]
    (when (>= p (.-end br)) (throw (ex-info "EOF" {})))
    (set! (.-pos br) (inc p))
    (let [^bytes backing (.-backing br)]
      (bit-and (aget backing p) 0xFF))))

(defn br-read-u16!
  ^long [^BufferReader br]
  (let [p (.-pos br)
        np (+ p 2)]
    (when (> np (.-end br)) (throw (ex-info "EOF" {})))
    (set! (.-pos br) np)
    (let [^bytes backing (.-backing br)]
      (+ (* (bit-and (aget backing p) 0xFF) 256)
         (bit-and (aget backing (+ p 1)) 0xFF)))))

(defn br-read-u24!
  ^long [^BufferReader br]
  (let [p (.-pos br)
        np (+ p 3)]
    (when (> np (.-end br)) (throw (ex-info "EOF" {})))
    (set! (.-pos br) np)
    (let [^bytes backing (.-backing br)]
      (+ (* (bit-and (aget backing p) 0xFF) 65536)
         (* (bit-and (aget backing (+ p 1)) 0xFF) 256)
         (bit-and (aget backing (+ p 2)) 0xFF)))))

(defn br-read-u32!
  ^long [^BufferReader br]
  (let [p (.-pos br)
        np (+ p 4)]
    (when (> np (.-end br)) (throw (ex-info "EOF" {})))
    (set! (.-pos br) np)
    (let [^bytes backing (.-backing br)]
      (+ (* (bit-and (aget backing p) 0xFF) 16777216)
         (* (bit-and (aget backing (+ p 1)) 0xFF) 65536)
         (* (bit-and (aget backing (+ p 2)) 0xFF) 256)
         (bit-and (aget backing (+ p 3)) 0xFF)))))

(defn br-read-u40!
  ^long [^BufferReader br]
  (let [p (.-pos br)
        np (+ p 5)]
    (when (> np (.-end br)) (throw (ex-info "EOF" {})))
    (set! (.-pos br) np)
    (let [^bytes backing (.-backing br)]
      (+ (* (bit-and (aget backing p) 0xFF) 4294967296)
         (* (bit-and (aget backing (+ p 1)) 0xFF) 16777216)
         (* (bit-and (aget backing (+ p 2)) 0xFF) 65536)
         (* (bit-and (aget backing (+ p 3)) 0xFF) 256)
         (bit-and (aget backing (+ p 4)) 0xFF)))))

(defn br-read-u48!
  ^long [^BufferReader br]
  (let [p (.-pos br)
        np (+ p 6)]
    (when (> np (.-end br)) (throw (ex-info "EOF" {})))
    (set! (.-pos br) np)
    (let [^bytes backing (.-backing br)]
      (+ (* (bit-and (aget backing p) 0xFF) 1099511627776)
         (* (bit-and (aget backing (+ p 1)) 0xFF) 4294967296)
         (* (bit-and (aget backing (+ p 2)) 0xFF) 16777216)
         (* (bit-and (aget backing (+ p 3)) 0xFF) 65536)
         (* (bit-and (aget backing (+ p 4)) 0xFF) 256)
         (bit-and (aget backing (+ p 5)) 0xFF)))))

(defn br-read-i64!
  ^long [^BufferReader br]
  (let [p (.-pos br)
        np (+ p 8)]
    (when (> np (.-end br)) (throw (ex-info "EOF" {})))
    (set! (.-pos br) np)
    (let [^bytes backing (.-backing br)
          hi (+ (* (aget backing p) 16777216)
                (* (bit-and (aget backing (+ p 1)) 0xFF) 65536)
                (* (bit-and (aget backing (+ p 2)) 0xFF) 256)
                (bit-and (aget backing (+ p 3)) 0xFF))
          lo (+ (* (bit-and (aget backing (+ p 4)) 0xFF) 16777216)
                (* (bit-and (aget backing (+ p 5)) 0xFF) 65536)
                (* (bit-and (aget backing (+ p 6)) 0xFF) 256)
                (bit-and (aget backing (+ p 7)) 0xFF))]
      (+ (* hi 4294967296) lo))))

(defn br-read-bytes!
  ^bytes [^BufferReader br length]
  (let [p (.-pos br)
        np (+ p length)]
    (when (> np (.-end br)) (throw (ex-info "EOF" {})))
    (set! (.-pos br) np)
    (java.util.Arrays/copyOfRange (.-backing br) p np)))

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

(defn br-read-utf8!
  ^String [^BufferReader br length]
  (let [p (.-pos br)
        np (+ p length)]
    (when (> np (.-end br)) (throw (ex-info "EOF" {})))
    (set! (.-pos br) np)
    (if (zero? length)
      ""
      (let [^bytes backing (.-backing br)]
        (if (and (<= length 32) (ascii-slice? backing p length))
          (String. backing 0 p length)
          (String. backing p length StandardCharsets/UTF_8))))))

(deftype BytesOutputStream [^:unsynchronized-mutable ^bytes arr
                            ^:unsynchronized-mutable ^long cap
                            ^:unsynchronized-mutable ^long bytesWritten]
  clojure.lang.IDeref
  (deref [this] (toByteArray this))
  IBuffer
  (reset [this] (set! (.-bytesWritten this) 0))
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
  (notifyBytesWritten [this n] (set! (.-bytesWritten this) (+ bytesWritten n)))
  (writeByte [this byte]
    (let [a (if (== bytesWritten cap)
              (let [new-cap (max 8 (* 2 cap))
                    bigger (byte-array new-cap)]
                (System/arraycopy arr 0 bigger 0 bytesWritten)
                (set! (.-arr this) bigger)
                (set! (.-cap this) new-cap)
                bigger)
              arr)]
      (aset a bytesWritten byte)
      (set! (.-bytesWritten this) (inc bytesWritten))))
  (writeBytes [this bytes] (writeBytes this bytes 0 (alength bytes)))
  (writeBytes [this bytes offset length]
    (let [needed (+ bytesWritten length)
          a (if (> needed cap)
              (let [new-cap (max needed (* 2 cap))
                    bigger (byte-array new-cap)]
                (System/arraycopy arr 0 bigger 0 bytesWritten)
                (set! (.-arr this) bigger)
                (set! (.-cap this) new-cap)
                bigger)
              arr)]
      (System/arraycopy bytes offset a bytesWritten length)
      (set! (.-bytesWritten this) needed))))

(defn- bos-grow!
  ^bytes [^BytesOutputStream bos ^bytes arr pos needed]
  (let [new-cap (max needed (* 2 (.-cap bos)))
        bigger (byte-array new-cap)]
    (System/arraycopy arr 0 bigger 0 pos)
    (set! (.-arr bos) bigger)
    (set! (.-cap bos) new-cap)
    bigger))

(defn bos-write-byte!
  [^BytesOutputStream bos b]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (inc pos)
        ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)]
    (aset a pos (if (< b 128) b (- b 256)))
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-bytes!
  [^BytesOutputStream bos ^bytes bs off len]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos len)
        ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)]
    (System/arraycopy bs off a pos len)
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-2!
  [^BytesOutputStream bos b0 b1]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 2)
        ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)]
    (aset a pos (if (< b0 128) b0 (- b0 256)))
    (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-3!
  [^BytesOutputStream bos b0 b1 b2]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 3)
        ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)]
    (aset a pos (if (< b0 128) b0 (- b0 256)))
    (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
    (aset a (+ pos 2) (if (< b2 128) b2 (- b2 256)))
    (set! (.-bytesWritten bos) needed)))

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

(defn- write-i64-at!
  [^bytes a pos i]
  (let [lo (bit-and i 0xFFFFFFFF)
        hi (bit-and (quot (- i lo) 4294967296) 0xFFFFFFFF)
        b0 (quot hi 16777216)
        b1 (bit-and (quot hi 65536) 0xFF)
        b2 (bit-and (quot hi 256) 0xFF)
        b3 (bit-and hi 0xFF)
        b4 (quot lo 16777216)
        b5 (bit-and (quot lo 65536) 0xFF)
        b6 (bit-and (quot lo 256) 0xFF)
        b7 (bit-and lo 0xFF)]
    (aset a pos (if (< b0 128) b0 (- b0 256)))
    (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
    (aset a (+ pos 2) (if (< b2 128) b2 (- b2 256)))
    (aset a (+ pos 3) (if (< b3 128) b3 (- b3 256)))
    (aset a (+ pos 4) (if (< b4 128) b4 (- b4 256)))
    (aset a (+ pos 5) (if (< b5 128) b5 (- b5 256)))
    (aset a (+ pos 6) (if (< b6 128) b6 (- b6 256)))
    (aset a (+ pos 7) (if (< b7 128) b7 (- b7 256)))))

(defn bos-write-i16!
  [^BytesOutputStream bos i]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 2)
        ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)
        u (bit-and i 0xFFFF)
        b0 (quot u 256)
        b1 (bit-and u 0xFF)]
    (aset a pos (if (< b0 128) b0 (- b0 256)))
    (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-i24!
  [^BytesOutputStream bos i]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 3)
        ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)
        u (bit-and i 0xFFFFFF)
        b0 (quot u 65536)
        b1 (bit-and (quot u 256) 0xFF)
        b2 (bit-and u 0xFF)]
    (aset a pos (if (< b0 128) b0 (- b0 256)))
    (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
    (aset a (+ pos 2) (if (< b2 128) b2 (- b2 256)))
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-i32!
  [^BytesOutputStream bos i]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 4)
        ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)]
    (write-u32-at! a pos (bit-and i 0xFFFFFFFF))
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-i40!
  [^BytesOutputStream bos i]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 5)
        ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)
        u (bit-and i 0xFFFFFFFFFF)
        b0 (quot u 4294967296)]
    (aset a pos (if (< b0 128) b0 (- b0 256)))
    (write-u32-at! a (+ pos 1) (bit-and u 0xFFFFFFFF))
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-i48!
  [^BytesOutputStream bos i]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 6)
        ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)
        u (bit-and i 0xFFFFFFFFFFFF)
        hi (quot u 4294967296)
        b0 (quot hi 256)
        b1 (bit-and hi 0xFF)]
    (aset a pos (if (< b0 128) b0 (- b0 256)))
    (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
    (write-u32-at! a (+ pos 2) (bit-and u 0xFFFFFFFF))
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-i64!
  [^BytesOutputStream bos i]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 8)
        ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)]
    (write-i64-at! a pos i)
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-tag-i16!
  [^BytesOutputStream bos tag u]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 3)
        ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)
        b1 (quot u 256)
        b2 (bit-and u 0xFF)]
    (aset a pos (if (< tag 128) tag (- tag 256)))
    (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
    (aset a (+ pos 2) (if (< b2 128) b2 (- b2 256)))
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-tag-i24!
  [^BytesOutputStream bos tag u]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 4)
        ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)
        b1 (quot u 65536)
        b2 (bit-and (quot u 256) 0xFF)
        b3 (bit-and u 0xFF)]
    (aset a pos (if (< tag 128) tag (- tag 256)))
    (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
    (aset a (+ pos 2) (if (< b2 128) b2 (- b2 256)))
    (aset a (+ pos 3) (if (< b3 128) b3 (- b3 256)))
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-tag-i32!
  [^BytesOutputStream bos tag u]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 5)
        ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)]
    (aset a pos (if (< tag 128) tag (- tag 256)))
    (write-u32-at! a (+ pos 1) u)
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-tag-i40!
  [^BytesOutputStream bos tag u]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 6)
        ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)
        b1 (quot u 4294967296)]
    (aset a pos (if (< tag 128) tag (- tag 256)))
    (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
    (write-u32-at! a (+ pos 2) (bit-and u 0xFFFFFFFF))
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-tag-i48!
  [^BytesOutputStream bos tag u]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 7)
        ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)
        hi (quot u 4294967296)
        b1 (quot hi 256)
        b2 (bit-and hi 0xFF)]
    (aset a pos (if (< tag 128) tag (- tag 256)))
    (aset a (+ pos 1) (if (< b1 128) b1 (- b1 256)))
    (aset a (+ pos 2) (if (< b2 128) b2 (- b2 256)))
    (write-u32-at! a (+ pos 3) (bit-and u 0xFFFFFFFF))
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-tag-i64!
  [^BytesOutputStream bos tag i]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 9)
        ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)]
    (aset a pos (if (< tag 128) tag (- tag 256)))
    (write-i64-at! a (+ pos 1) i)
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-uuid!
  [^BytesOutputStream bos msb lsb]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 19)
        ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)]
    (aset a pos -61) ; 0xC3 codes/_UUID
    (aset a (+ pos 1) -39) ; 0xD9 codes/BYTES
    (aset a (+ pos 2) 16)
    (write-i64-at! a (+ pos 3) msb)
    (write-i64-at! a (+ pos 11) lsb)
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-short-ascii!
  "Write a Fressian-framed short ASCII string (<= 24 chars) directly into bos
   without allocating an intermediate byte-array. Returns true on success or
   false if the string is longer than 24 chars or contains any non-ASCII char
   (leaving bos's bytesWritten unchanged)."
  [^BytesOutputStream bos ^String s]
  (let [n (.length s)]
    (if (> n 24)
      false
      (let [pos (.-bytesWritten bos)
            hdr (if (< n 8) 1 2)
            needed (+ pos hdr n)
            arr (.-arr bos)
            ^bytes a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)
            base (+ pos hdr)]
        (if (< n 8)
          (aset a pos (- (+ 0xDA n) 256))
          (do
            (aset a pos -29) ; 0xE3 codes/STRING
            (aset a (+ pos 1) n)))
        (loop [i 0]
          (if (< i n)
            (let [c (int (.charAt s i))]
              (if (< c 128)
                (do
                  (aset a (+ base i) c)
                  (recur (inc i)))
                false))
            (do
              (set! (.-bytesWritten bos) needed)
              true)))))))

(defn bos-to-byte-array
  ^bytes [^BytesOutputStream bos]
  (let [arr (.-arr bos)
        n (.-bytesWritten bos)]
    (if (== n (.-cap bos))
      arr
      (java.util.Arrays/copyOf arr n))))

(defn byte-stream [] (BytesOutputStream. (byte-array 256) 256 0))

(defn with-capacity [n]
  (let [c (max 1 (int n))]
    (BytesOutputStream. (byte-array c) c 0)))

(deftype BufferWriter [^bytes backing ^long backing-offset ^:unsynchronized-mutable ^long bytesWritten]
  IBuffer
  (reset [this] (set! (.-bytesWritten this) 0))
  (getByte [_this index] (aget backing (+ backing-offset index)))
  (getBytes [_this offset length]
    (let [start (+ backing-offset offset)]
      (java.util.Arrays/copyOfRange backing start (+ start length))))
  IBufferWriter
  (getFreeCapacity [_this] (- (alength backing) backing-offset bytesWritten))
  (room? [this length] (<= length (getFreeCapacity this)))
  (getBytesWritten [_this] bytesWritten)
  (notifyBytesWritten [this n] (set! (.-bytesWritten this) (+ bytesWritten n)))
  (writeByte [this byte]
    (let [idx (+ backing-offset bytesWritten)]
      (if (< idx (alength backing))
        (do (aset backing idx byte)
            (set! (.-bytesWritten this) (inc bytesWritten))
            this)
        (throw (ex-info "BufferWriter out of room" {})))))
  (writeBytes [this bytes] (writeBytes this bytes 0 (alength bytes)))
  (writeBytes [this bytes offset length]
    (let [idx (+ backing-offset bytesWritten)]
      (if (<= (+ idx length) (alength backing))
        (do (System/arraycopy bytes offset backing idx length)
            (set! (.-bytesWritten this) (+ bytesWritten length))
            this)
        (throw (ex-info "BufferWriter out of room" {}))))))

(defn readable-buffer
  "Build a BufferReader over a collection of bytes."
  ([backing] (readable-buffer backing 0))
  ([backing backing-offset]
   (cond
     (bytes? backing)
     (let [off (long (or backing-offset 0))]
       (BufferReader. backing off (alength ^bytes backing) off))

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
