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
    (bit-and (aget (.-backing br) p) 0xFF)))

(defn br-read-u16!
  ^long [^BufferReader br]
  (let [p (.-pos br)
        np (+ p 2)]
    (when (> np (.-end br)) (throw (ex-info "EOF" {})))
    (set! (.-pos br) np)
    (let [backing (.-backing br)]
      (bit-or (bit-shift-left (bit-and (aget backing p) 0xFF) 8)
              (bit-and (aget backing (+ p 1)) 0xFF)))))

(defn br-read-u24!
  ^long [^BufferReader br]
  (let [p (.-pos br)
        np (+ p 3)]
    (when (> np (.-end br)) (throw (ex-info "EOF" {})))
    (set! (.-pos br) np)
    (let [backing (.-backing br)]
      (bit-or (bit-shift-left (bit-and (aget backing p) 0xFF) 16)
              (bit-or (bit-shift-left (bit-and (aget backing (+ p 1)) 0xFF) 8)
                      (bit-and (aget backing (+ p 2)) 0xFF))))))

(defn br-read-u32!
  ^long [^BufferReader br]
  (let [p (.-pos br)
        np (+ p 4)]
    (when (> np (.-end br)) (throw (ex-info "EOF" {})))
    (set! (.-pos br) np)
    (let [backing (.-backing br)]
      (bit-or (bit-shift-left (bit-and (aget backing p) 0xFF) 24)
              (bit-or (bit-shift-left (bit-and (aget backing (+ p 1)) 0xFF) 16)
                      (bit-or (bit-shift-left (bit-and (aget backing (+ p 2)) 0xFF) 8)
                              (bit-and (aget backing (+ p 3)) 0xFF)))))))

(defn br-read-u40!
  ^long [^BufferReader br]
  (let [p (.-pos br)
        np (+ p 5)]
    (when (> np (.-end br)) (throw (ex-info "EOF" {})))
    (set! (.-pos br) np)
    (let [backing (.-backing br)]
      (bit-or (bit-shift-left (bit-and (aget backing p) 0xFF) 32)
              (bit-or (bit-shift-left (bit-and (aget backing (+ p 1)) 0xFF) 24)
                      (bit-or (bit-shift-left (bit-and (aget backing (+ p 2)) 0xFF) 16)
                              (bit-or (bit-shift-left (bit-and (aget backing (+ p 3)) 0xFF) 8)
                                      (bit-and (aget backing (+ p 4)) 0xFF))))))))

(defn br-read-u48!
  ^long [^BufferReader br]
  (let [p (.-pos br)
        np (+ p 6)]
    (when (> np (.-end br)) (throw (ex-info "EOF" {})))
    (set! (.-pos br) np)
    (let [backing (.-backing br)]
      (bit-or (bit-shift-left (bit-and (aget backing p) 0xFF) 40)
              (bit-or (bit-shift-left (bit-and (aget backing (+ p 1)) 0xFF) 32)
                      (bit-or (bit-shift-left (bit-and (aget backing (+ p 2)) 0xFF) 24)
                              (bit-or (bit-shift-left (bit-and (aget backing (+ p 3)) 0xFF) 16)
                                      (bit-or (bit-shift-left (bit-and (aget backing (+ p 4)) 0xFF) 8)
                                              (bit-and (aget backing (+ p 5)) 0xFF)))))))))

(defn br-read-i64!
  ^long [^BufferReader br]
  (let [p (.-pos br)
        np (+ p 8)]
    (when (> np (.-end br)) (throw (ex-info "EOF" {})))
    (set! (.-pos br) np)
    (let [backing (.-backing br)]
      (bit-or (bit-shift-left (bit-and (aget backing p) 0xFF) 56)
              (bit-or (bit-shift-left (bit-and (aget backing (+ p 1)) 0xFF) 48)
                      (bit-or (bit-shift-left (bit-and (aget backing (+ p 2)) 0xFF) 40)
                              (bit-or (bit-shift-left (bit-and (aget backing (+ p 3)) 0xFF) 32)
                                      (bit-or (bit-shift-left (bit-and (aget backing (+ p 4)) 0xFF) 24)
                                              (bit-or (bit-shift-left (bit-and (aget backing (+ p 5)) 0xFF) 16)
                                                      (bit-or (bit-shift-left (bit-and (aget backing (+ p 6)) 0xFF) 8)
                                                              (bit-and (aget backing (+ p 7)) 0xFF)))))))))))

(defn br-read-bytes!
  ^bytes [^BufferReader br length]
  (let [p (.-pos br)
        np (+ p length)]
    (when (> np (.-end br)) (throw (ex-info "EOF" {})))
    (set! (.-pos br) np)
    (java.util.Arrays/copyOfRange (.-backing br) p np)))

(defn br-read-utf8!
  ^String [^BufferReader br length]
  (let [p (.-pos br)
        np (+ p length)]
    (when (> np (.-end br)) (throw (ex-info "EOF" {})))
    (set! (.-pos br) np)
    (if (zero? length)
      ""
      (String. (.-backing br) p length StandardCharsets/UTF_8))))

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
        a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)]
    (aset a pos b)
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-bytes!
  [^BytesOutputStream bos ^bytes bs off len]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos len)
        a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)]
    (System/arraycopy bs off a pos len)
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-2!
  [^BytesOutputStream bos b0 b1]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 2)
        a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)]
    (aset a pos b0)
    (aset a (+ pos 1) b1)
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-3!
  [^BytesOutputStream bos b0 b1 b2]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 3)
        a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)]
    (aset a pos b0)
    (aset a (+ pos 1) b1)
    (aset a (+ pos 2) b2)
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-4!
  [^BytesOutputStream bos b0 b1 b2 b3]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 4)
        a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)]
    (aset a pos b0)
    (aset a (+ pos 1) b1)
    (aset a (+ pos 2) b2)
    (aset a (+ pos 3) b3)
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-5!
  [^BytesOutputStream bos b0 b1 b2 b3 b4]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 5)
        a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)]
    (aset a pos b0)
    (aset a (+ pos 1) b1)
    (aset a (+ pos 2) b2)
    (aset a (+ pos 3) b3)
    (aset a (+ pos 4) b4)
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-6!
  [^BytesOutputStream bos b0 b1 b2 b3 b4 b5]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 6)
        a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)]
    (aset a pos b0)
    (aset a (+ pos 1) b1)
    (aset a (+ pos 2) b2)
    (aset a (+ pos 3) b3)
    (aset a (+ pos 4) b4)
    (aset a (+ pos 5) b5)
    (set! (.-bytesWritten bos) needed)))

(defn bos-write-8!
  [^BytesOutputStream bos b0 b1 b2 b3 b4 b5 b6 b7]
  (let [pos (.-bytesWritten bos)
        arr (.-arr bos)
        needed (+ pos 8)
        a (if (> needed (.-cap bos)) (bos-grow! bos arr pos needed) arr)]
    (aset a pos b0)
    (aset a (+ pos 1) b1)
    (aset a (+ pos 2) b2)
    (aset a (+ pos 3) b3)
    (aset a (+ pos 4) b4)
    (aset a (+ pos 5) b5)
    (aset a (+ pos 6) b6)
    (aset a (+ pos 7) b7)
    (set! (.-bytesWritten bos) needed)))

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
