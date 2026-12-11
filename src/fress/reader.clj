(ns fress.reader
  "Ported from upstream's fress.reader.

  Differences from upstream, beyond the mechanical JS-isms -> jolt
  translation already established elsewhere in this port:

  - internalReadString/readUTF8 use jolt's real `(String. bytes \"UTF-8\")`
    instead of upstream's hand-rolled byte-by-byte UTF-8 decoder (needed
    upstream only because it wanted to avoid depending on TextDecoder
    being present in every JS host).

  - internalReadInt's 32/40/48-bit packed cases need no goog.math.Long at
    all — same reasoning as fress.impl.raw-input: jolt's bit-shift-left/
    bit-or on a `long` wrap exactly like raw 64-bit two's-complement
    arithmetic, which is exactly what combining a few high 'packing' bits
    with a lower N-bit unsigned value needs.

  - The priority/struct caches (which need TRUE mutation, not a persistent
    data structure — readAndCacheObject- reserves a slot with a sentinel
    value *before* recursively reading the object, specifically so a
    circular reference back to that same slot resolves correctly) use a
    backing object-array directly rather than reinventing a growable vector.

  - FressianReader is a deftype with explicit ^:unsynchronized-mutable
    fields, not a defrecord: upstream's defrecord + set! on priorityCache/
    structCache only works because cljs records compile to plain mutable
    JS objects; real Clojure (and jolt) needs deftype + an explicit mutable
    annotation for that (same fix as fress.impl.adler32).

  - readUUID/readIntArray/readLongArray/etc. read straight into
    java.util.UUID/int-array/long-array/float-array/double-array/
    object-array — no BigInt64Array-vs-safe-integer dance for longs (a jolt
    long already holds any 64-bit value exactly) and no hex-string UUID
    reconstruction (java.util.UUID has a (long, long) constructor that
    takes the msb/lsb straight, matching how the JVM's own default UUID
    read handler does it, and how fress.writer's writeUUID now writes them).

  - The WASM-only STR (0xF2) code (codes.clj: 'WASM read-only') is dropped:
    jolt-fressian's own writer never emits it, and there is no WASM memory
    concept here for it to read from."
  (:require [fress.impl.buffer :as buf]
            [fress.impl.raw-input :as rawIn]
            [fress.impl.codes :as codes]
            [fress.impl.ranges :as ranges]
            [fress.impl.table :as table]
            [fress.impl.bigint :as bn]
            [fress.impl.bigdec :as bd]
            [fress.util :as util])
  (:import [java.nio ByteBuffer]
           [java.nio.charset StandardCharsets]))

(def ^:dynamic *keywordize-keys* false) ;; this can be lossy!

(defrecord StructType [tag fields])
(defrecord TaggedObject [tag value])

(defprotocol IFressianReader
  (read- [this code])
  (readNextCode [this])
  (readBoolean [this])
  (readInt [this])
  (readDouble [this])
  (readFloat [this])
  (readInt32 [this])
  (readObject [this])
  (readCount- [this])
  (readObjects- [this length])
  (readClosedList [this])
  (readOpenList [this])
  (readAndCacheObject- [this cache])
  (lookupCache [this cache index])
  (validateFooter [this] [this calculatedLength magicFromStream])
  (handleStruct- [this tag fields])
  (getHandler- [this tag])
  (getPriorityCache- [this])
  (getStructCache- [this])
  (resetCaches [this]))

(defprotocol IReaderFast
  (fastReadU8- [this])
  (fastReadU16- [this])
  (fastReadU24- [this])
  (fastReadU32- [this])
  (fastReadU40- [this])
  (fastReadU48- [this])
  (fastReadI64- [this])
  (fastReadDouble- [this])
  (fastReadBytes- [this length])
  (fastReadUtf8- [this length])
  (fastReadObj- [this])
  (fastReadCode- [this code])
  (fastReadKeyword- [this])
  (fastReadAndCachePriority- [this])
  (fastPcacheGet- [this index])
  (fastReadMapEntries- [this len])
  (fastReadList- [this length])
  (fastReadDoubleArr- [this length])
  (fastReadUuid- [this])
  (fastSyncPos- [this]))

(def UNDER_CONSTRUCTION (Object.))

(deftype ObjCache [^:unsynchronized-mutable arr
                   ^:unsynchronized-mutable ^long len])

(def ^:private array-map-cutoff
  "clojure.data.fressian's map read handler builds a PersistentArrayMap when
  the flat key/value list is shorter than 16 -- fewer than 8 entries -- and a
  PersistentHashMap at or above it. Matched exactly so a map read off the wire
  has the same type, and so the same iteration order, as it does on the JVM."
  16)

(declare internalRead internalReadInt read-int! read-count! read-object!
         read-float-raw! internalReadDouble handle-struct! read-objects-array!
         read-and-cache-obj! lookup-cache-obj! struct-cache! obj-cache-add! obj-cache-get!
         read-map! read-set! read-inst! read-symbol! bytes->long
         internalReadChunkedBytes internalReadChunkedString readUTF8)

(defn- decode-utf8-slice
  ^String [^bytes b p len]
  (if (zero? len)
    ""
    (if (and (<= len 32) (buf/ascii-slice? b p len))
      (String. b 0 p len)
      (String. b p len StandardCharsets/UTF_8))))

(deftype FressianReader [raw-in fast-br ^bytes fast-backing ^long fast-end
                         handlers-map ^boolean default-core?
                         ^:unsynchronized-mutable ^long fast-pos
                         ^:unsynchronized-mutable fast-bb
                         ^:unsynchronized-mutable pcache-arr
                         ^:unsynchronized-mutable ^long pcache-len
                         ^:unsynchronized-mutable structCache
                         ^:unsynchronized-mutable kw-ns-idx
                         ^:unsynchronized-mutable kw-arr]
  IReaderFast
  (fastSyncPos- [_this]
    (when fast-backing
      (set! (.-pos ^fress.impl.buffer.BufferReader fast-br) fast-pos)))

  (fastReadU8- [_this]
    (if fast-backing
      (let [p fast-pos]
        (when (>= p fast-end) (throw (ex-info "EOF" {})))
        (set! fast-pos (inc p))
        (let [^bytes b fast-backing]
          (bit-and (aget b p) 0xFF)))
      (if fast-br
        (buf/fastReadU8 fast-br)
        (rawIn/read-byte! raw-in))))

  (fastReadU16- [_this]
    (if fast-backing
      (let [p fast-pos
            np (+ p 2)]
        (when (> np fast-end) (throw (ex-info "EOF" {})))
        (set! fast-pos np)
        (let [^bytes b fast-backing]
          (+ (* (bit-and (aget b p) 0xFF) 256)
             (bit-and (aget b (+ p 1)) 0xFF))))
      (if fast-br
        (buf/fastReadU16 fast-br)
        (rawIn/read-int16! raw-in))))

  (fastReadU24- [_this]
    (if fast-backing
      (let [p fast-pos
            np (+ p 3)]
        (when (> np fast-end) (throw (ex-info "EOF" {})))
        (set! fast-pos np)
        (let [^bytes b fast-backing]
          (+ (* (bit-and (aget b p) 0xFF) 65536)
             (* (bit-and (aget b (+ p 1)) 0xFF) 256)
             (bit-and (aget b (+ p 2)) 0xFF))))
      (if fast-br
        (buf/fastReadU24 fast-br)
        (rawIn/read-int24! raw-in))))

  (fastReadU32- [_this]
    (if fast-backing
      (let [p fast-pos
            np (+ p 4)]
        (when (> np fast-end) (throw (ex-info "EOF" {})))
        (set! fast-pos np)
        (let [^bytes b fast-backing]
          (+ (* (bit-and (aget b p) 0xFF) 16777216)
             (* (bit-and (aget b (+ p 1)) 0xFF) 65536)
             (* (bit-and (aget b (+ p 2)) 0xFF) 256)
             (bit-and (aget b (+ p 3)) 0xFF))))
      (if fast-br
        (buf/fastReadU32 fast-br)
        (rawIn/read-int32! raw-in))))

  (fastReadU40- [_this]
    (if fast-backing
      (let [p fast-pos
            np (+ p 5)]
        (when (> np fast-end) (throw (ex-info "EOF" {})))
        (set! fast-pos np)
        (let [^bytes b fast-backing]
          (+ (* (bit-and (aget b p) 0xFF) 4294967296)
             (* (bit-and (aget b (+ p 1)) 0xFF) 16777216)
             (* (bit-and (aget b (+ p 2)) 0xFF) 65536)
             (* (bit-and (aget b (+ p 3)) 0xFF) 256)
             (bit-and (aget b (+ p 4)) 0xFF))))
      (if fast-br
        (buf/fastReadU40 fast-br)
        (rawIn/read-int40! raw-in))))

  (fastReadU48- [_this]
    (if fast-backing
      (let [p fast-pos
            np (+ p 6)]
        (when (> np fast-end) (throw (ex-info "EOF" {})))
        (set! fast-pos np)
        (let [^bytes b fast-backing]
          (+ (* (bit-and (aget b p) 0xFF) 1099511627776)
             (* (bit-and (aget b (+ p 1)) 0xFF) 4294967296)
             (* (bit-and (aget b (+ p 2)) 0xFF) 16777216)
             (* (bit-and (aget b (+ p 3)) 0xFF) 65536)
             (* (bit-and (aget b (+ p 4)) 0xFF) 256)
             (bit-and (aget b (+ p 5)) 0xFF))))
      (if fast-br
        (buf/fastReadU48 fast-br)
        (rawIn/read-int48! raw-in))))

  (fastReadI64- [_this]
    (if fast-backing
      (let [p fast-pos
            np (+ p 8)]
        (when (> np fast-end) (throw (ex-info "EOF" {})))
        (set! fast-pos np)
        (let [^ByteBuffer buf (or fast-bb (let [nb (ByteBuffer/wrap fast-backing)]
                                            (set! fast-bb nb)
                                            nb))]
          (.getLong buf p)))
      (if fast-br
        (buf/fastReadI64 fast-br)
        (rawIn/read-int64! raw-in))))

  (fastReadDouble- [_this]
    (if fast-backing
      (let [p fast-pos
            np (+ p 8)]
        (when (> np fast-end) (throw (ex-info "EOF" {})))
        (set! fast-pos np)
        (let [^ByteBuffer buf (or fast-bb (let [nb (ByteBuffer/wrap fast-backing)]
                                            (set! fast-bb nb)
                                            nb))]
          (.getDouble buf p)))
      (if fast-br
        (buf/fastReadDouble fast-br)
        (rawIn/read-double! raw-in))))

  (fastReadBytes- [_this length]
    (if fast-backing
      (let [p fast-pos
            np (+ p length)]
        (when (> np fast-end) (throw (ex-info "EOF" {})))
        (set! fast-pos np)
        (java.util.Arrays/copyOfRange fast-backing p np))
      (if fast-br
        (buf/fastReadBytes fast-br length)
        (rawIn/read-fully! raw-in length))))

  (fastReadUtf8- [_this length]
    (if fast-backing
      (let [p fast-pos
            np (+ p length)]
        (when (> np fast-end) (throw (ex-info "EOF" {})))
        (set! fast-pos np)
        (decode-utf8-slice fast-backing p length))
      (if fast-br
        (buf/fastReadUtf8 fast-br length)
        (rawIn/read-utf8! raw-in length))))

  (fastPcacheGet- [_this index]
    (if (< index pcache-len)
      (let [^objects arr pcache-arr
            o (aget arr index)]
        (if (identical? o UNDER_CONSTRUCTION)
          (throw (ex-info "Unable to resolve circular reference in cache" {}))
          o))
      (throw (ex-info (str "Requested object beyond end of cache at " index) {}))))

  (fastReadAndCachePriority- [this]
    (let [n pcache-len
          ^objects arr (or pcache-arr
                           (let [a (object-array 32)]
                             (set! pcache-arr a)
                             a))
          ^objects arr (if (== n (alength arr))
                         (let [bigger (object-array (* 2 n))]
                           (System/arraycopy arr 0 bigger 0 n)
                           (set! pcache-arr bigger)
                           bigger)
                         arr)]
      (aset arr n UNDER_CONSTRUCTION)
      (set! pcache-len (inc n))
      (if fast-backing
        (let [p fast-pos]
          (when (>= p fast-end) (throw (ex-info "EOF" {})))
          (let [^bytes b fast-backing
                sb (aget b p)]
            (cond
              (and (>= sb -38) (< sb -30)) ; 0xDA..0xE1 packed string 0..7
              (let [slen (+ sb 38)
                    start (inc p)
                    np (+ start slen)]
                (when (> np fast-end) (throw (ex-info "EOF" {})))
                (set! fast-pos np)
                (let [o (decode-utf8-slice b start slen)]
                  (aset arr n o)
                  o))

              (== sb -29) ; 0xE3 codes/STRING
              (let [lp (inc p)]
                (when (>= lp fast-end) (throw (ex-info "EOF" {})))
                (let [lb (aget b lp)]
                  (if (>= lb 0) ; 0..63 (note: lb <= 63 for packed 1-byte count; >63 is 2-byte packed int!)
                    (if (<= lb 63)
                      (let [start (+ lp 1)
                            np (+ start lb)]
                        (when (> np fast-end) (throw (ex-info "EOF" {})))
                        (set! fast-pos np)
                        (let [o (decode-utf8-slice b start lb)]
                          (aset arr n o)
                          o))
                      (do
                        (set! fast-pos (inc lp))
                        (let [slen (internalReadInt this lb)
                              o (fastReadUtf8- this slen)]
                          (aset arr n o)
                          o)))
                    (do
                      (set! fast-pos (inc lp))
                      (let [slen (internalReadInt this (bit-and lb 0xFF))
                            o (fastReadUtf8- this slen)]
                        (aset arr n o)
                        o)))))

              :else
              (do
                (set! fast-pos (inc p))
                (let [o (fastReadCode- this (bit-and sb 0xFF))
                      ^objects live-arr pcache-arr]
                  (aset live-arr n o)
                  o)))))
        (let [code (fastReadU8- this)
              o (cond
                  (and (>= code codes/STRING_PACKED_LENGTH_START)
                       (< code codes/STRING_PACKED_LENGTH_END))
                  (fastReadUtf8- this (- code codes/STRING_PACKED_LENGTH_START))

                  (== code codes/STRING)
                  (fastReadUtf8- this (read-count! this))

                  :else
                  (fastReadCode- this code))
              ^objects live-arr pcache-arr]
          (aset live-arr n o)
          o))))

  (fastReadKeyword- [this]
    (if fast-backing
      (let [p fast-pos]
        (when (>= p fast-end) (throw (ex-info "EOF" {})))
        (let [^bytes b fast-backing
              sb1 (aget b p)]
          (cond
            (== sb1 -9) ; 0xF7 codes/NULL
            (let [p2 (inc p)]
              (when (>= p2 fast-end) (throw (ex-info "EOF" {})))
              (let [sb2 (aget b p2)]
                (cond
                  (== sb2 -51) ; 0xCD PUT_PRIORITY_CACHE
                  (do
                    (set! fast-pos (+ p 2))
                    (keyword nil (fastReadAndCachePriority- this)))

                  (and (>= sb2 -128) (< sb2 -96)) ; 0x80..0x9F packed priority cache
                  (let [name-slot (+ sb2 128)]
                    (set! fast-pos (+ p 2))
                    (let [^ints nidx kw-ns-idx]
                      (if (and nidx (== (aget nidx name-slot) -1))
                        (aget ^objects kw-arr name-slot)
                        (let [name-str (fastPcacheGet- this name-slot)
                              kw (keyword nil name-str)]
                          (when (string? name-str)
                            (let [^ints ni (or nidx
                                               (let [^ints a (int-array 32)]
                                                 (dotimes [i 32] (aset a i -2))
                                                 (set! kw-ns-idx a)
                                                 (set! kw-arr (object-array 32))
                                                 a))
                                  ^objects ka kw-arr]
                              (aset ni name-slot -1)
                              (aset ka name-slot kw)))
                          kw))))

                  :else
                  (do
                    (set! fast-pos (+ p 2))
                    (keyword nil (fastReadCode- this (bit-and sb2 0xFF)))))))

            (and (>= sb1 -128) (< sb1 -96)) ; 0x80..0x9F packed priority cache ns
            (let [ns-slot (+ sb1 128)
                  p2 (inc p)]
              (when (>= p2 fast-end) (throw (ex-info "EOF" {})))
              (let [sb2 (aget b p2)]
                (cond
                  (and (>= sb2 -128) (< sb2 -96)) ; 0x80..0x9F packed priority cache name
                  (let [name-slot (+ sb2 128)]
                    (set! fast-pos (+ p 2))
                    (let [^ints nidx kw-ns-idx]
                      (if (and nidx (== (aget nidx name-slot) ns-slot))
                        (aget ^objects kw-arr name-slot)
                        (let [ns-str (fastPcacheGet- this ns-slot)
                              name-str (fastPcacheGet- this name-slot)
                              kw (keyword ns-str name-str)]
                          (when (and (or (nil? ns-str) (string? ns-str)) (string? name-str))
                            (let [^ints ni (or nidx
                                               (let [^ints a (int-array 32)]
                                                 (dotimes [i 32] (aset a i -2))
                                                 (set! kw-ns-idx a)
                                                 (set! kw-arr (object-array 32))
                                                 a))
                                  ^objects ka kw-arr]
                              (aset ni name-slot ns-slot)
                              (aset ka name-slot kw)))
                          kw))))

                  (== sb2 -51) ; 0xCD PUT_PRIORITY_CACHE
                  (do
                    (set! fast-pos (+ p 2))
                    (let [ns-str (fastPcacheGet- this ns-slot)
                          name-str (fastReadAndCachePriority- this)]
                      (keyword ns-str name-str)))

                  :else
                  (do
                    (set! fast-pos (+ p 2))
                    (let [ns-str (fastPcacheGet- this ns-slot)
                          name-str (fastReadCode- this (bit-and sb2 0xFF))]
                      (keyword ns-str name-str))))))

            (== sb1 -51) ; 0xCD PUT_PRIORITY_CACHE
            (do
              (set! fast-pos (inc p))
              (let [ns-str (fastReadAndCachePriority- this)
                    p2 fast-pos]
                (when (>= p2 fast-end) (throw (ex-info "EOF" {})))
                (let [sb2 (aget b p2)]
                  (set! fast-pos (inc p2))
                  (if (== sb2 -51)
                    (keyword ns-str (fastReadAndCachePriority- this))
                    (keyword ns-str (fastReadCode- this (bit-and sb2 0xFF)))))))

            :else
            (do
              (set! fast-pos (inc p))
              (let [ns-str (fastReadCode- this (bit-and sb1 0xFF))
                    name-str (fastReadObj- this)]
                (keyword ns-str name-str))))))
      ;; fallback path (checksum or non-bytes input)
      (let [c1 (fastReadU8- this)]
        (cond
          (== c1 codes/NULL)
          (let [c2 (fastReadU8- this)]
            (cond
              (== c2 codes/PUT_PRIORITY_CACHE)
              (keyword nil (fastReadAndCachePriority- this))

              (and (>= c2 codes/PRIORITY_CACHE_PACKED_START)
                   (< c2 codes/PRIORITY_CACHE_PACKED_END))
              (let [name-slot (- c2 codes/PRIORITY_CACHE_PACKED_START)
                    ^ints nidx kw-ns-idx]
                (if (and nidx (== (aget nidx name-slot) -1))
                  (aget ^objects kw-arr name-slot)
                  (let [name-str (fastPcacheGet- this name-slot)
                        kw (keyword nil name-str)]
                    (when (string? name-str)
                      (let [^ints ni (or nidx
                                         (let [^ints a (int-array 32)]
                                           (dotimes [i 32] (aset a i -2))
                                           (set! kw-ns-idx a)
                                           (set! kw-arr (object-array 32))
                                           a))
                            ^objects ka kw-arr]
                        (aset ni name-slot -1)
                        (aset ka name-slot kw)))
                    kw)))

              :else
              (keyword nil (fastReadCode- this c2))))

          (and (>= c1 codes/PRIORITY_CACHE_PACKED_START)
               (< c1 codes/PRIORITY_CACHE_PACKED_END))
          (let [ns-slot (- c1 codes/PRIORITY_CACHE_PACKED_START)
                c2 (fastReadU8- this)]
            (cond
              (and (>= c2 codes/PRIORITY_CACHE_PACKED_START)
                   (< c2 codes/PRIORITY_CACHE_PACKED_END))
              (let [name-slot (- c2 codes/PRIORITY_CACHE_PACKED_START)
                    ^ints nidx kw-ns-idx]
                (if (and nidx (== (aget nidx name-slot) ns-slot))
                  (aget ^objects kw-arr name-slot)
                  (let [ns-str (fastPcacheGet- this ns-slot)
                        name-str (fastPcacheGet- this name-slot)
                        kw (keyword ns-str name-str)]
                    (when (and (or (nil? ns-str) (string? ns-str)) (string? name-str))
                      (let [^ints ni (or nidx
                                         (let [^ints a (int-array 32)]
                                           (dotimes [i 32] (aset a i -2))
                                           (set! kw-ns-idx a)
                                           (set! kw-arr (object-array 32))
                                           a))
                            ^objects ka kw-arr]
                        (aset ni name-slot ns-slot)
                        (aset ka name-slot kw)))
                    kw)))

              (== c2 codes/PUT_PRIORITY_CACHE)
              (let [ns-str (fastPcacheGet- this ns-slot)
                    name-str (fastReadAndCachePriority- this)]
                (keyword ns-str name-str))

              :else
              (let [ns-str (fastPcacheGet- this ns-slot)
                    name-str (fastReadCode- this c2)]
                (keyword ns-str name-str))))

          (== c1 codes/PUT_PRIORITY_CACHE)
          (let [ns-str (fastReadAndCachePriority- this)
                c2 (fastReadU8- this)
                name-str (if (== c2 codes/PUT_PRIORITY_CACHE)
                           (fastReadAndCachePriority- this)
                           (fastReadCode- this c2))]
            (keyword ns-str name-str))

          :else
          (let [ns-str (fastReadCode- this c1)
                name-str (fastReadObj- this)]
            (keyword ns-str name-str))))))

  (fastReadUuid- [this]
    (if fast-backing
      (let [p fast-pos
            np (+ p 18)]
        (if (<= np fast-end)
          (let [^bytes b fast-backing]
            (if (and (== (aget b p) -39) ; 0xD9 codes/BYTES
                     (== (aget b (+ p 1)) 16))
              (let [^ByteBuffer buf (or fast-bb (let [nb (ByteBuffer/wrap fast-backing)]
                                                  (set! fast-bb nb)
                                                  nb))]
                (set! fast-pos np)
                (java.util.UUID. (.getLong buf (+ p 2)) (.getLong buf (+ p 10))))
              (let [code (fastReadU8- this)]
                (if (== code codes/BYTES)
                  (let [len (read-count! this)]
                    (if (== len 16)
                      (let [msb (fastReadI64- this)
                            lsb (fastReadI64- this)]
                        (java.util.UUID. msb lsb))
                      (throw (ex-info (str "invalid UUID buffer size:" len) {}))))
                  (let [^bytes bytes (fastReadCode- this code)]
                    (when-not (== (alength bytes) 16)
                      (throw (ex-info (str "invalid UUID buffer size:" (alength bytes)) {})))
                    (java.util.UUID. (bytes->long bytes 0) (bytes->long bytes 8)))))))
          (let [code (fastReadU8- this)]
            (if (== code codes/BYTES)
              (let [len (read-count! this)]
                (if (== len 16)
                  (let [msb (fastReadI64- this)
                        lsb (fastReadI64- this)]
                    (java.util.UUID. msb lsb))
                  (throw (ex-info (str "invalid UUID buffer size:" len) {}))))
              (let [^bytes bytes (fastReadCode- this code)]
                (when-not (== (alength bytes) 16)
                  (throw (ex-info (str "invalid UUID buffer size:" (alength bytes)) {})))
                (java.util.UUID. (bytes->long bytes 0) (bytes->long bytes 8)))))))
      (if fast-br
        (or (buf/fastReadUuid fast-br)
            (let [code (buf/fastReadU8 fast-br)]
              (if (== code codes/BYTES)
                (let [len (read-count! this)]
                  (if (== len 16)
                    (let [msb (buf/fastReadI64 fast-br)
                          lsb (buf/fastReadI64 fast-br)]
                      (java.util.UUID. msb lsb))
                    (throw (ex-info (str "invalid UUID buffer size:" len) {}))))
                (let [^bytes bytes (fastReadCode- this code)]
                  (when-not (== (alength bytes) 16)
                    (throw (ex-info (str "invalid UUID buffer size:" (alength bytes)) {})))
                  (java.util.UUID. (bytes->long bytes 0) (bytes->long bytes 8))))))
        (let [code (rawIn/read-byte! raw-in)]
          (if (== code codes/BYTES)
            (let [len (read-count! this)]
              (if (== len 16)
                (let [msb (rawIn/read-int64! raw-in)
                      lsb (rawIn/read-int64! raw-in)]
                  (java.util.UUID. msb lsb))
                (throw (ex-info (str "invalid UUID buffer size:" len) {}))))
            (let [^bytes bytes (fastReadCode- this code)]
              (when-not (== (alength bytes) 16)
                (throw (ex-info (str "invalid UUID buffer size:" (alength bytes)) {})))
              (java.util.UUID. (bytes->long bytes 0) (bytes->long bytes 8))))))))

  (fastReadList- [this length]
    (if (and fast-backing (pos? length))
      (let [^bytes b fast-backing
            e fast-end]
        (loop [i 0 p fast-pos v (transient [])]
          (if (< i length)
            (do
              (when (>= p e)
                (set! fast-pos p)
                (throw (ex-info "EOF" {})))
              (let [sb (aget b p)]
                (cond
                  (== sb -6) ; 0xFA codes/DOUBLE
                  (let [np (+ p 9)]
                    (when (> np e)
                      (set! fast-pos p)
                      (throw (ex-info "EOF" {})))
                    (let [^ByteBuffer buf (or fast-bb (let [nb (ByteBuffer/wrap b)]
                                                        (set! fast-bb nb)
                                                        nb))]
                      (recur (inc i) np (conj! v (.getDouble buf (+ p 1))))))

                  (== sb -5) ; 0xFB DOUBLE_0
                  (recur (inc i) (inc p) (conj! v 0.0))

                  (== sb -4) ; 0xFC DOUBLE_1
                  (recur (inc i) (inc p) (conj! v 1.0))

                  (and (>= sb 0) (<= sb 63)) ; 1-byte packed int
                  (recur (inc i) (inc p) (conj! v sb))

                  (and default-core? (== sb -54)) ; 0xCA codes/KEY
                  (do
                    (set! fast-pos (inc p))
                    (let [kw (fastReadKeyword- this)]
                      (recur (inc i) fast-pos (conj! v kw))))

                  :else
                  (do
                    (set! fast-pos (inc p))
                    (let [item (fastReadCode- this (bit-and sb 0xFF))]
                      (recur (inc i) fast-pos (conj! v item)))))))
            (do
              (set! fast-pos p)
              (persistent! v)))))
      (loop [i 0 v (transient [])]
        (if (< i length)
          (recur (inc i) (conj! v (fastReadObj- this)))
          (persistent! v)))))

  (fastReadMapEntries- [this len]
    (let [pairs (quot len 2)]
      (if (zero? pairs)
        {}
        (let [init (if (< len array-map-cutoff)
                     (transient {})
                     (transient clojure.lang.PersistentHashMap/EMPTY))]
          (if (and fast-backing default-core? (not *keywordize-keys*))
            (let [^bytes b fast-backing
                  e fast-end]
              (loop [i 0 m init]
                (if (< i pairs)
                  (let [p fast-pos]
                    (when (>= p e) (throw (ex-info "EOF" {})))
                    (let [ksb (aget b p)
                          k (if (== ksb -54) ; 0xCA codes/KEY
                              (do (set! fast-pos (inc p))
                                  (fastReadKeyword- this))
                              (do (set! fast-pos (inc p))
                                  (fastReadCode- this (bit-and ksb 0xFF))))
                          vp fast-pos]
                      (when (>= vp e) (throw (ex-info "EOF" {})))
                      (let [vsb (aget b vp)
                            v (cond
                                (and (>= vsb 0) (<= vsb 63))
                                (do (set! fast-pos (inc vp)) vsb)

                                (== vsb -6) ; 0xFA codes/DOUBLE
                                (let [np (+ vp 9)]
                                  (when (> np e) (throw (ex-info "EOF" {})))
                                  (set! fast-pos np)
                                  (let [^ByteBuffer buf (or fast-bb (let [nb (ByteBuffer/wrap b)]
                                                                      (set! fast-bb nb)
                                                                      nb))]
                                    (.getDouble buf (+ vp 1))))

                                (== vsb -5) (do (set! fast-pos (inc vp)) 0.0)
                                (== vsb -4) (do (set! fast-pos (inc vp)) 1.0)
                                (== vsb -9) (do (set! fast-pos (inc vp)) nil)
                                (== vsb -11) (do (set! fast-pos (inc vp)) true)
                                (== vsb -10) (do (set! fast-pos (inc vp)) false)

                                (and (>= vsb -38) (< vsb -30)) ; packed short string 0..7
                                (let [slen (+ vsb 38)
                                      start (inc vp)
                                      np (+ start slen)]
                                  (when (> np e) (throw (ex-info "EOF" {})))
                                  (set! fast-pos np)
                                  (decode-utf8-slice b start slen))

                                (== vsb -54) ; 0xCA KEY
                                (do (set! fast-pos (inc vp))
                                    (fastReadKeyword- this))

                                (== vsb -61) ; 0xC3 _UUID
                                (do (set! fast-pos (inc vp))
                                    (fastReadUuid- this))

                                :else
                                (do (set! fast-pos (inc vp))
                                    (fastReadCode- this (bit-and vsb 0xFF))))]
                        (recur (inc i) (assoc! m k v)))))
                  (persistent! m))))
            (if-not *keywordize-keys*
              (loop [i 0 m init]
                (if (< i pairs)
                  (let [k (fastReadObj- this)
                        v (fastReadObj- this)]
                    (recur (inc i) (assoc! m k v)))
                  (persistent! m)))
              (loop [i 0 m init]
                (if (< i pairs)
                  (let [k (fastReadObj- this)
                        k (if (string? k) (keyword k) k)
                        v (fastReadObj- this)]
                    (recur (inc i) (assoc! m k v)))
                  (persistent! m)))))))))

  (fastReadDoubleArr- [this length]
    (if fast-backing
      (let [^doubles out (double-array length)]
        (when (pos? length)
          (let [^bytes b fast-backing
                ^ByteBuffer buf (or fast-bb (let [nb (ByteBuffer/wrap b)]
                                              (set! fast-bb nb)
                                              nb))
                e fast-end]
            (loop [i 0 p fast-pos]
              (if (< i length)
                (do
                  (when (>= p e)
                    (set! fast-pos p)
                    (throw (ex-info "EOF" {})))
                  (let [code (aget b p)]
                    (cond
                      (== code -6) ; 0xFA codes/DOUBLE
                      (let [np (+ p 9)]
                        (when (> np e)
                          (set! fast-pos p)
                          (throw (ex-info "EOF" {})))
                        (aset out i (.getDouble buf (+ p 1)))
                        (recur (inc i) np))

                      (== code -5) ; 0xFB DOUBLE_0
                      (do (aset out i 0.0)
                          (recur (inc i) (inc p)))

                      (== code -4) ; 0xFC DOUBLE_1
                      (do (aset out i 1.0)
                          (recur (inc i) (inc p)))

                      :else
                      (do
                        (set! fast-pos (inc p))
                        (aset out i (double (internalReadDouble this (bit-and code 0xFF))))
                        (recur (inc i) fast-pos)))))
                (set! fast-pos p)))))
        out)
      (if fast-br
        (buf/fastReadDoubleArray fast-br length (fn [code] (internalReadDouble this code)))
        (let [^doubles arr (double-array length)]
          (dotimes [i length] (aset arr i (double (internalReadDouble this (fastReadU8- this)))))
          arr))))

  (fastReadObj- [this]
    (if fast-backing
      (let [p fast-pos]
        (when (>= p fast-end) (throw (ex-info "EOF" {})))
        (let [^bytes b fast-backing
              sb (aget b p)]
          (set! fast-pos (inc p))
          (if (and (>= sb 0) (<= sb 63))
            sb
            (fastReadCode- this (bit-and sb 0xFF)))))
      (fastReadCode- this (fastReadU8- this))))

  (fastReadCode- [this code]
    (if (< code 0x80)
      ;; packed 1..7-byte integers (0x00..0x7F)
      (if (<= code 0x3F)
        code
        (internalReadInt this code))
      (if (< code 0xA0)
        ;; packed priority cache (0x80..0x9F)
        (fastPcacheGet- this (- code codes/PRIORITY_CACHE_PACKED_START))
        (if (< code 0xD0)
          (if (< code 0xC0)
            ;; 0xA0..0xBF: struct cache packed, typed arrays, UTF8
            (cond
              (< code codes/STRUCT_CACHE_PACKED_END)
              (let [^StructType st (obj-cache-get! (struct-cache! this) (- code codes/STRUCT_CACHE_PACKED_START))]
                (handle-struct! this (.-tag st) (.-fields st)))

              (== code codes/DOUBLE_ARRAY) (handle-struct! this "double[]" 2)
              (== code codes/LONG_ARRAY) (handle-struct! this "long[]" 2)
              (== code codes/INT_ARRAY) (handle-struct! this "int[]" 2)
              (== code codes/FLOAT_ARRAY) (handle-struct! this "float[]" 2)
              (== code codes/BOOLEAN_ARRAY) (handle-struct! this "boolean[]" 2)
              (== code codes/OBJECT_ARRAY) (handle-struct! this "Object[]" 2)
              (== code codes/UTF8) (readUTF8 this)

              :else
              (throw (ex-info (str "unmatched code: " code) {:code code})))
            ;; 0xC0..0xCF: core struct tags & priority cache ops
            (cond
              (== code codes/KEY)
              (if default-core? (fastReadKeyword- this) (handle-struct! this "key" 2))

              (== code codes/PUT_PRIORITY_CACHE)
              (fastReadAndCachePriority- this)

              (== code codes/MAP)
              (if default-core? (read-map! this) (handle-struct! this "map" 1))

              (== code codes/_UUID)
              (if default-core? (fastReadUuid- this) (handle-struct! this "uuid" 2))

              (== code codes/INST)
              (if default-core? (read-inst! this) (handle-struct! this "inst" 1))

              (== code codes/SET)
              (if default-core? (read-set! this) (handle-struct! this "set" 1))

              (== code codes/SYM)
              (if default-core? (read-symbol! this) (handle-struct! this "sym" 2))

              (== code codes/GET_PRIORITY_CACHE)
              (fastPcacheGet- this (read-count! this))

              (== code codes/FOOTER)
              (do
                (when fast-backing
                  (set! (.-pos ^fress.impl.buffer.BufferReader fast-br) fast-pos))
                (let [calculated-length (dec (rawIn/bytes-read raw-in))
                      magic (+ (* codes/FOOTER 16777216) (fastReadU24- this))]
                  (validateFooter this calculated-length magic)
                  (fastReadObj- this)))

              (== code codes/REGEX) (handle-struct! this "regex" 1)
              (== code codes/URI) (handle-struct! this "uri" 1)
              (== code codes/BIGINT) (handle-struct! this "bigint" 1)
              (== code codes/BIGDEC) (handle-struct! this "bigdec" 2)
              (== code codes/ERROR) (fastReadObj- this)

              :else
              (throw (ex-info (str "unmatched code: " code) {:code code}))))
          (if (< code 0xF0)
            ;; 0xD0..0xEF: strings, lists, bytes, structtype
            (cond
              (and (>= code codes/STRING_PACKED_LENGTH_START) (< code codes/STRING_PACKED_LENGTH_END))
              (fastReadUtf8- this (- code codes/STRING_PACKED_LENGTH_START))

              (== code codes/STRING)
              (fastReadUtf8- this (read-count! this))

              (and (>= code codes/LIST_PACKED_LENGTH_START) (< code codes/LIST_PACKED_LENGTH_END))
              (fastReadList- this (- code codes/LIST_PACKED_LENGTH_START))

              (== code codes/LIST)
              (fastReadList- this (read-count! this))

              (< code codes/BYTES_PACKED_LENGTH_END)
              (fastReadBytes- this (- code codes/BYTES_PACKED_LENGTH_START))

              (== code codes/BYTES)
              (fastReadBytes- this (read-count! this))

              (== code codes/STRUCTTYPE)
              (let [tag (fastReadObj- this)
                    n-fields (read-count! this)]
                (obj-cache-add! (struct-cache! this) (StructType. tag n-fields))
                (handle-struct! this tag n-fields))

              (== code codes/BYTES_CHUNK)
              (internalReadChunkedBytes this)

              (== code codes/STRING_CHUNK)
              (internalReadChunkedString this (read-count! this))

              (== code codes/BEGIN_CLOSED_LIST)
              (let [handler (getHandler- this "list")]
                (handler (readClosedList this)))

              (== code codes/BEGIN_OPEN_LIST)
              (let [handler (getHandler- this "list")]
                (handler (readOpenList this)))

              :else
              (throw (ex-info (str "unmatched code: " code) {:code code})))
            ;; 0xF0..0xFF: primitives, struct, reset
            (cond
              (== code codes/DOUBLE) (fastReadDouble- this)
              (== code codes/NULL) nil
              (== code codes/TRUE) true
              (== code codes/FALSE) false
              (== code codes/INT) (fastReadI64- this)
              (== code codes/DOUBLE_0) 0.0
              (== code codes/DOUBLE_1) 1.0
              (== code 0xFF) -1
              (== code codes/FLOAT) (read-float-raw! this)

              (== code codes/STRUCT)
              (let [^StructType st (obj-cache-get! (struct-cache! this) (read-count! this))]
                (handle-struct! this (.-tag st) (.-fields st)))

              (== code codes/RESET_CACHES)
              (do (resetCaches this) (fastReadObj- this))

              :else
              (throw (ex-info (str "unmatched code: " code) {:code code}))))))))

  IFressianReader
  (readNextCode [this] (fastReadU8- this))
  (readInt [this] (read-int! this))
  (readInt32 [this] (read-count! this))
  (readCount- [this] (read-count! this))
  (read- [this code] (fastReadCode- this code))
  (readObject [this] (fastReadObj- this))
  (readFloat [this]
    (let [code (fastReadU8- this)]
      (if (== code codes/FLOAT)
        (read-float-raw! this)
        (let [o (fastReadCode- this code)]
          (if (number? o)
            o
            (do (fastSyncPos- this)
                (util/expected "float" code (rawIn/bytes-read raw-in) o)))))))
  (readDouble [this] (internalReadDouble this (fastReadU8- this)))
  (readBoolean [this]
    (let [code (fastReadU8- this)]
      (cond
        (== code codes/TRUE) true
        (== code codes/FALSE) false
        :else
        (let [o (fastReadCode- this code)]
          (if (boolean? o)
            o
            (do (fastSyncPos- this)
                (util/expected "boolean" code (rawIn/bytes-read raw-in) o)))))))

  (getStructCache- [this] (struct-cache! this))
  (getPriorityCache- [this] this)
  (resetCaches [_this]
    (when (pos? pcache-len)
      (let [^objects a pcache-arr]
        (dotimes [i pcache-len] (aset a i nil)))
      (set! pcache-len 0))
    (when structCache
      (let [^ObjCache sc structCache
            n (.-len sc)
            ^objects a (.-arr sc)]
        (dotimes [i n] (aset a i nil))
        (set! (.-len sc) 0)))
    (when kw-ns-idx
      (set! kw-ns-idx nil)
      (set! kw-arr nil)))
  (getHandler- [_this tag]
    (let [handler (get handlers-map tag)]
      (if (nil? handler)
        (throw (ex-info (str "no read handler for tag: " (pr-str tag)) {}))
        handler)))
  (handleStruct- [this tag fields] (handle-struct! this tag fields))
  (readObjects- [this length] (read-objects-array! this length))
  (readClosedList [this]
    (loop [objects (transient [])]
      (let [code (fastReadU8- this)]
        (if (== code codes/END_COLLECTION)
          (persistent! objects)
          (recur (conj! objects (fastReadCode- this code)))))))
  (readOpenList [this]
    (loop [objects (transient [])]
      (let [code (try (fastReadU8- this) (catch Exception _ codes/END_COLLECTION))]
        (if (== code codes/END_COLLECTION)
          (persistent! objects)
          (recur (conj! objects (fastReadCode- this code)))))))
  (readAndCacheObject- [this cache] (read-and-cache-obj! this cache))
  (lookupCache [this cache index] (lookup-cache-obj! this cache index))
  (validateFooter [this]
    (when fast-backing
      (set! (.-pos ^fress.impl.buffer.BufferReader fast-br) fast-pos))
    (let [calculated-length (rawIn/bytes-read raw-in)
          magic-from-stream (rawIn/read-int32! raw-in)]
      (when fast-backing
        (set! fast-pos (.-pos ^fress.impl.buffer.BufferReader fast-br)))
      (validateFooter this calculated-length magic-from-stream)))
  (validateFooter [this calculated-length magic-from-stream]
    (when fast-backing
      (set! (.-pos ^fress.impl.buffer.BufferReader fast-br) fast-pos))
    (if-not (== magic-from-stream codes/FOOTER_MAGIC)
      (throw (ex-info (str "Invalid footer magic, expected " codes/FOOTER_MAGIC " got " magic-from-stream) {}))
      (let [length-from-stream (rawIn/read-int32! raw-in)]
        (if-not (== length-from-stream calculated-length)
          (throw (ex-info (str "Invalid footer length, expected " calculated-length " got " length-from-stream) {}))
          (do
            (rawIn/validate-checksum! raw-in)
            (when fast-backing
              (set! fast-pos (.-pos ^fress.impl.buffer.BufferReader fast-br)))
            (resetCaches this)))))))

(defn- read-float-raw! [^FressianReader rdr]
  (if (or (.-fast-backing rdr) (.-fast-br rdr))
    (Float/intBitsToFloat (unchecked-int (fastReadU32- rdr)))
    (rawIn/read-float! (.-raw-in rdr))))

(defn read-object!
  "Direct non-protocol readObject for FressianReader."
  [^FressianReader rdr]
  (fastReadObj- rdr))

(defn- read-int! [^FressianReader rdr]
  (internalReadInt rdr (fastReadU8- rdr)))

(defn- read-count! [^FressianReader rdr]
  (let [code (fastReadU8- rdr)]
    (if (<= code 0x3F)
      code
      (let [i (internalReadInt rdr code)]
        (when (or (< i -2147483648) (> i 2147483647))
          (throw (ex-info (str "value " i " out of range for i32") {})))
        i))))

(defn- struct-cache! ^ObjCache [^FressianReader rdr]
  (or (.-structCache rdr)
      (let [c (ObjCache. (object-array 8) 0)]
        (set! (.-structCache rdr) c)
        c)))

(defn- obj-cache-add! [^ObjCache cache v]
  (let [n (.-len cache)
        ^objects arr (.-arr cache)
        ^objects arr (if (== n (alength arr))
                       (let [bigger (object-array (* 2 n))]
                         (System/arraycopy arr 0 bigger 0 n)
                         (set! (.-arr cache) bigger)
                         bigger)
                       arr)]
    (aset arr n v)
    (set! (.-len cache) (inc n))
    n))

(defn- obj-cache-get! [^ObjCache cache index]
  (if (< index (.-len cache))
    (let [^objects arr (.-arr cache)
          o (aget arr index)]
      (if (identical? o UNDER_CONSTRUCTION)
        (throw (ex-info "Unable to resolve circular reference in cache" {}))
        o))
    (throw (ex-info (str "Requested object beyond end of cache at " index) {}))))

(defn- read-and-cache-obj! [^FressianReader rdr cache]
  (if (identical? cache rdr)
    (fastReadAndCachePriority- rdr)
    (let [^ObjCache c cache
          idx (obj-cache-add! c UNDER_CONSTRUCTION)
          o (fastReadObj- rdr)
          ^objects arr (.-arr c)]
      (aset arr idx o)
      o)))

(defn- lookup-cache-obj! [^FressianReader rdr cache index]
  (if (identical? cache rdr)
    (fastPcacheGet- rdr index)
    (obj-cache-get! cache index)))

(defn- read-objects-array! [^FressianReader rdr length]
  (let [^objects objects (object-array length)]
    (loop [i 0]
      (when (< i length)
        (aset objects i (fastReadObj- rdr))
        (recur (inc i))))
    objects))

(defn- handle-struct! [^FressianReader rdr tag fields]
  (let [handler (get (.-handlers-map rdr) tag)]
    (if (nil? handler)
      (TaggedObject. tag (read-objects-array! rdr fields))
      (handler rdr tag fields))))

(defn internalReadString [rdr length]
  (fastReadUtf8- rdr length))

(defn readUTF8
  [rdr]
  (fastReadUtf8- rdr (read-count! rdr)))

(defn internalReadDouble [rdr code]
  (cond
    (== code codes/DOUBLE) (fastReadDouble- rdr)
    (== code codes/DOUBLE_0) 0.0
    (== code codes/DOUBLE_1) 1.0
    :else
    (let [o (fastReadCode- rdr code)]
      (if (number? o)
        o
        (do (fastSyncPos- rdr)
            (util/expected "double" code (rawIn/bytes-read (.-raw-in rdr)) o))))))

(defn internalReadInt
  [rdr code]
  (cond
    (<= 0x00 code 0x3F)
    code

    (<= 0x40 code 0x5F)
    (+ (* (- code codes/INT_PACKED_2_ZERO) 256) (fastReadU8- rdr))

    (<= 0x60 code 0x6F)
    (+ (* (- code codes/INT_PACKED_3_ZERO) 65536) (fastReadU16- rdr))

    (<= 0x70 code 0x73)
    (+ (* (- code codes/INT_PACKED_4_ZERO) 16777216) (fastReadU24- rdr))

    (<= 0x74 code 0x77)
    (+ (* (- code codes/INT_PACKED_5_ZERO) 4294967296) (fastReadU32- rdr))

    (<= 0x78 code 0x7B)
    (+ (* (- code codes/INT_PACKED_6_ZERO) 1099511627776) (fastReadU40- rdr))

    (<= 0x7C code 0x7F)
    (+ (* (- code codes/INT_PACKED_7_ZERO) 281474976710656) (fastReadU48- rdr))

    (== code 0xFF) -1

    (== code codes/INT)
    (fastReadI64- rdr)

    :else
    (let [o (fastReadCode- rdr code)]
      (if (number? o) o
        (do (fastSyncPos- rdr)
            (util/expected "i64" code (rawIn/bytes-read (.-raw-in rdr)) o))))))

(defn internalReadList [rdr length]
  (fastReadList- rdr length))

(defn internalReadBytes
  "called on codes/BYTES"
  [rdr length]
  (fastReadBytes- rdr length))

(defn internalReadChunkedBytes
  "called on codes/BYTES_CHUNK"
  [rdr]
  (loop [chunks [] code codes/BYTES_CHUNK]
    (if (== code codes/BYTES_CHUNK)
      (let [cnt (read-count! rdr)]
        (recur (conj chunks (internalReadBytes rdr cnt)) (fastReadU8- rdr)))
      (do
        (when-not (== code codes/BYTES)
          (throw (ex-info (str "conclusion of chunked bytes " code) {})))
        (let [chunks (conj chunks (internalReadBytes rdr (read-count! rdr)))
              total (reduce + (map alength chunks))
              result (byte-array total)]
          (loop [cs chunks pos 0]
            (when (seq cs)
              (let [c (first cs)]
                (System/arraycopy c 0 result pos (alength c))
                (recur (rest cs) (+ pos (alength c))))))
          result)))))

(defn internalReadChunkedString [rdr length]
  (let [sb (StringBuilder. ^String (fastReadUtf8- rdr length))]
    (loop []
      (let [code (fastReadU8- rdr)]
        (cond
          (<= codes/STRING_PACKED_LENGTH_START code (+ codes/STRING_PACKED_LENGTH_START 7))
          (.append sb ^String (fastReadUtf8- rdr (- code codes/STRING_PACKED_LENGTH_START)))

          (== code codes/STRING)
          (.append sb ^String (fastReadUtf8- rdr (read-count! rdr)))

          (== code codes/STRING_CHUNK)
          (do (.append sb ^String (fastReadUtf8- rdr (read-count! rdr)))
              (recur))

          :else
          (do (fastSyncPos- rdr)
              (util/expected "chunked string" code (rawIn/bytes-read (.-raw-in rdr)))))))
    (.toString sb)))

(defn internalRead [^FressianReader rdr code]
  (fastReadCode- rdr code))

(defn- read-set-entries [^FressianReader rdr len]
  (loop [i 0 s (transient #{})]
    (if (< i len)
      (recur (inc i) (conj! s (fastReadObj- rdr)))
      (persistent! s))))

(defn- read-set! [^FressianReader rdr]
  (let [code (fastReadU8- rdr)]
    (cond
      (and (>= code codes/LIST_PACKED_LENGTH_START)
           (< code codes/LIST_PACKED_LENGTH_END))
      (read-set-entries rdr (- code codes/LIST_PACKED_LENGTH_START))

      (== code codes/LIST)
      (read-set-entries rdr (read-count! rdr))

      :else
      (into #{} (fastReadCode- rdr code)))))

(defn readSet [rdr _ _]
  (read-set! rdr))

(defn- build-map [kvs]
  (if (< (count kvs) array-map-cutoff)
    (apply array-map kvs)
    (apply hash-map kvs)))

(defn- read-map! [^FressianReader rdr]
  (let [code (fastReadU8- rdr)]
    (cond
      (and (>= code codes/LIST_PACKED_LENGTH_START)
           (< code codes/LIST_PACKED_LENGTH_END))
      (let [len (- code codes/LIST_PACKED_LENGTH_START)]
        (if (even? len)
          (fastReadMapEntries- rdr len)
          (build-map (fastReadList- rdr len))))

      (== code codes/LIST)
      (let [len (read-count! rdr)]
        (if (even? len)
          (fastReadMapEntries- rdr len)
          (build-map (fastReadList- rdr len))))

      :else
      (let [kvs (fastReadCode- rdr code)]
        (build-map
          (if-not *keywordize-keys*
            kvs
            (map-indexed (fn [i x] (if (and (even? i) (string? x)) (keyword x) x)) kvs)))))))

(defn readMap [rdr _ _]
  (read-map! rdr))

(defn readIntArray [^FressianReader rdr _ _]
  (let [length (read-int! rdr)
        ^ints arr (int-array length)]
    (loop [i 0]
      (when (< i length)
        (aset arr i (read-int! rdr))
        (recur (inc i))))
    arr))

(defn readLongArray [^FressianReader rdr _ _]
  (let [length (read-int! rdr)
        ^longs arr (long-array length)]
    (loop [i 0]
      (when (< i length)
        (aset arr i (read-int! rdr))
        (recur (inc i))))
    arr))

(defn readFloatArray [^FressianReader rdr _ _]
  (let [length (read-int! rdr)
        ^floats arr (float-array length)]
    (if (or (.-fast-backing rdr) (.-fast-br rdr))
      (loop [i 0]
        (when (< i length)
          (let [code (fastReadU8- rdr)
                v (if (== code codes/FLOAT)
                    (Float/intBitsToFloat (unchecked-int (fastReadU32- rdr)))
                    (let [o (fastReadCode- rdr code)]
                      (if (number? o)
                        o
                        (do (fastSyncPos- rdr)
                            (util/expected "float" code (rawIn/bytes-read (.-raw-in rdr)) o)))))]
            (aset arr i (float v))
            (recur (inc i)))))
      (dotimes [i length] (aset arr i (float (readFloat rdr)))))
    arr))

(defn readDoubleArray [^FressianReader rdr _ _]
  (fastReadDoubleArr- rdr (read-int! rdr)))

(defn readObjectArray [^FressianReader rdr _ _]
  (let [length (read-int! rdr)
        ^objects arr (object-array length)]
    (loop [i 0]
      (when (< i length)
        (aset arr i (fastReadObj- rdr))
        (recur (inc i))))
    arr))

(defn readBooleanArray [^FressianReader rdr _ _]
  (let [length (read-int! rdr)
        ^booleans arr (boolean-array length)]
    (loop [i 0]
      (when (< i length)
        (let [code (fastReadU8- rdr)
              v (cond
                  (== code codes/TRUE) true
                  (== code codes/FALSE) false
                  :else
                  (let [o (fastReadCode- rdr code)]
                    (if (boolean? o)
                      o
                      (do (fastSyncPos- rdr)
                          (util/expected "boolean" code (rawIn/bytes-read (.-raw-in rdr)) o)))))]
          (aset arr i v)
          (recur (inc i)))))
    arr))

(defn- bytes->long
  "MSB-first signed 64-bit reconstruction from 8 already-read bytes at off."
  [^bytes bs off]
  (let [hi (+ (* (aget bs off) 16777216)
              (* (bit-and (aget bs (+ off 1)) 0xFF) 65536)
              (* (bit-and (aget bs (+ off 2)) 0xFF) 256)
              (bit-and (aget bs (+ off 3)) 0xFF))
        lo (+ (* (bit-and (aget bs (+ off 4)) 0xFF) 16777216)
              (* (bit-and (aget bs (+ off 5)) 0xFF) 65536)
              (* (bit-and (aget bs (+ off 6)) 0xFF) 256)
              (bit-and (aget bs (+ off 7)) 0xFF))]
    (+ (* hi 4294967296) lo)))

(defn readUUID [rdr _ _]
  (fastReadUuid- rdr))

(defn readRegex [rdr _ _]
  (re-pattern (fastReadObj- rdr)))

(defn readUri [rdr _ _]
  (java.net.URI. (fastReadObj- rdr)))

(defn- read-inst! [^FressianReader rdr]
  (java.util.Date. (long (read-int! rdr))))

(defn readInst [rdr _ _]
  (read-inst! rdr))

(defn readKeyword [rdr _ _]
  (fastReadKeyword- rdr))

(defn- read-symbol! [^FressianReader rdr]
  (let [ns-s (fastReadObj- rdr)
        nm-s (fastReadObj- rdr)]
    (symbol ns-s nm-s)))

(defn readSymbol [rdr _ _]
  (read-symbol! rdr))

(defn readRecord [rdr _tag _component-count name->map-ctor]
  (let [rname (fastReadObj- rdr)
        rmap (fastReadObj- rdr)]
    (if-let [rcons (get name->map-ctor (name rname))]
      (rcons rmap)
      (TaggedObject. "record" [rname rmap]))))

(defn readBigInt
  [rdr _ _]
  (bn/bytes->bigint (fastReadObj- rdr)))

(defn readBigDecimal
  "BIGDEC (0xC7) carries two fields: the unscaled value as bytes (a bigint) and
   an integer scale. Value = unscaled x 10^-scale. Mirrors JVM Fressian's default
   BigDecimal read; returns a fress.impl.bigdec/Bigdec."
  [rdr _ _]
  (let [unscaled (bn/bytes->bigint (fastReadObj- rdr))
        scale (fastReadObj- rdr)]
    (bd/->Bigdec unscaled scale)))

(defn readChar
  [rdr _ _]
  (char (fastReadObj- rdr)))

(def default-read-handlers
  (table/from-array
    ["list" (fn [objectArray] (vec objectArray))
     "utf8" (fn [rdr _ _] (readUTF8 rdr))
     "set" readSet
     "map" readMap
     "int[]" readIntArray
     "long[]" readLongArray
     "float[]" readFloatArray
     "double[]" readDoubleArray
     "boolean[]" readBooleanArray
     "Object[]" readObjectArray
     "uuid" readUUID
     "regex" readRegex
     "uri" readUri
     "inst" readInst
     "key" readKeyword
     "sym" readSymbol
     "char" readChar
     "bigint" readBigInt
     "bigdec" readBigDecimal]))

(def ^:private max-read-handler-cache-entries 32)

(defn- effective-read-map
  [handlers-map name->map-ctor]
  (if (contains? handlers-map "record")
    handlers-map
    (assoc handlers-map "record"
           (fn [rdr tag field-count]
             (readRecord rdr tag field-count name->map-ctor)))))

(defn- make-read-lookup
  [effective-map]
  (fn lookup [_rdr tag]
    (get effective-map tag)))

(defn- make-read-bundle [user-handlers]
  (let [handlers (if (empty? user-handlers)
                   default-read-handlers
                   (table/add-handlers (table/from-table default-read-handlers) user-handlers))
        handlers-map (table/as-map handlers)
        default-effective (effective-read-map handlers-map nil)
        default-lookup (make-read-lookup default-effective)
        default-core? (and (identical? (get handlers-map "map") readMap)
                           (identical? (get handlers-map "set") readSet)
                           (identical? (get handlers-map "key") readKeyword)
                           (identical? (get handlers-map "sym") readSymbol)
                           (identical? (get handlers-map "uuid") readUUID)
                           (identical? (get handlers-map "inst") readInst))]
    {:handlers-map handlers-map
     :default-effective default-effective
     :default-lookup default-lookup
     :default-core? default-core?}))

(def ^:private default-read-bundle
  (make-read-bundle nil))

(def ^:private read-bundle-cache
  (atom {:last-k nil :last-v nil :entries []}))

(defn- lookup-read-bundle-entry [entries k]
  (loop [i 0 n (count entries)]
    (when (< i n)
      (let [e (nth entries i)]
        (if (identical? (nth e 0) k)
          (nth e 1)
          (recur (inc i) n))))))

(defn- cache-read-bundle! [k v]
  (swap! read-bundle-cache
         (fn [{:keys [entries]}]
           (let [entries (if (>= (count entries) max-read-handler-cache-entries)
                           (subvec entries 1)
                           entries)]
             {:last-k k
              :last-v v
              :entries (conj entries [k v])})))
  v)

(declare valid-user-handlers?)

(defn- get-read-bundle [user-handlers]
  (if (nil? user-handlers)
    default-read-bundle
    (let [c @read-bundle-cache]
      (if (identical? user-handlers (:last-k c))
        (:last-v c)
        (if (empty? user-handlers)
          (do
            (assert (valid-user-handlers? user-handlers))
            default-read-bundle)
          (or (lookup-read-bundle-entry (:entries c) user-handlers)
              (do
                (assert (valid-user-handlers? user-handlers))
                (cache-read-bundle! user-handlers (make-read-bundle user-handlers)))))))))

(defn build-lookup
  [user-handlers name->map-ctor]
  (let [bundle (if (empty? user-handlers)
                 default-read-bundle
                 (make-read-bundle user-handlers))]
    (if (nil? name->map-ctor)
      (:default-lookup bundle)
      (make-read-lookup (effective-read-map (:handlers-map bundle) name->map-ctor)))))

(defn valid-handler-key?
  [k]
  (if (coll? k)
    (every? string? k)
    (string? k)))

(defn valid-user-handlers? [uh]
  (and (map? uh)
       (every? fn? (vals uh))
       (every? valid-handler-key? (keys uh))))

(defn valid-name->map-ctor? [m]
  (and (map? m)
       (every? string? (keys m))
       (every? fn? (vals m))))

(defn reader*
  "Direct non-varargs reader constructor used by fress.api/read and reader."
  [in handlers checksum? offset name->map-ctor]
  (let [bundle (get-read-bundle handlers)
        _ (when name->map-ctor
            (assert (valid-name->map-ctor? name->map-ctor)))
        _ (when offset
            (assert (util/valid-pointer? offset) "fress.reader/reader given invalid pointer as offset"))
        off (long (or offset 0))
        checksum? (boolean checksum?)
        eff-map (if (nil? name->map-ctor)
                  (:default-effective bundle)
                  (effective-read-map (:handlers-map bundle) name->map-ctor))
        default-core? (boolean (:default-core? bundle))]
    (if (and (not checksum?) (bytes? in))
      (let [^bytes bs in
            end (alength bs)
            br (buf/->BufferReader bs off end off nil)
            raw-in (rawIn/->RawInput br nil true)]
        (FressianReader. raw-in br bs end eff-map default-core? off nil nil 0 nil nil nil))
      (let [raw-in (rawIn/raw-input in off checksum?)
            fast-br (when (and (not checksum?)
                               (instance? fress.impl.raw_input.RawInput raw-in)
                               (.-br? ^fress.impl.raw_input.RawInput raw-in))
                      (.-in ^fress.impl.raw_input.RawInput raw-in))]
        (FressianReader. raw-in fast-br nil 0 eff-map default-core? 0 nil nil 0 nil nil nil)))))

(defn reader
  [in & {:keys [handlers checksum? offset name->map-ctor]
         :or {handlers nil, checksum? false}}]
  (reader* in handlers checksum? offset name->map-ctor))
