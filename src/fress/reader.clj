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
    real java.util.ArrayList directly, exactly like upstream's own
    ArrayList usage, rather than reinventing a growable vector.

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
            [fress.util :as util]))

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

(def UNDER_CONSTRUCTION (Object.))

(deftype ObjCache [^:unsynchronized-mutable arr
                   ^:unsynchronized-mutable ^long len])

(deftype KwCache [ns-idx kws])

(declare internalRead internalReadInt read-byte! read-int! read-count! read-object!
         read-float-raw! internalReadDouble handle-struct! read-objects-array!
         read-and-cache-obj! lookup-cache-obj! struct-cache!
         read-keyword! read-map! read-set! read-uuid! read-inst! read-symbol!)

(deftype FressianReader [raw-in fast-br handlers-map ^boolean default-core?
                         ^:unsynchronized-mutable pcache-arr
                         ^:unsynchronized-mutable ^long pcache-len
                         ^:unsynchronized-mutable structCache
                         ^:unsynchronized-mutable kwCache]
  IFressianReader
  (readNextCode [this] (read-byte! this))
  (readInt [this] (read-int! this))
  (readInt32 [this] (read-count! this))
  (readCount- [this] (read-count! this))
  (read- [this code] (internalRead this code))
  (readObject [this] (read-object! this))
  (readFloat [this]
    (let [code (read-byte! this)]
      (if (== code codes/FLOAT)
        (read-float-raw! this)
        (let [o (internalRead this code)]
          (if (number? o) o (util/expected "float" code (rawIn/bytes-read raw-in) o))))))
  (readDouble [this] (internalReadDouble this (read-byte! this)))
  (readBoolean [this]
    (let [code (read-byte! this)]
      (cond
        (== code codes/TRUE) true
        (== code codes/FALSE) false
        :else
        (let [o (internalRead this code)]
          (if (boolean? o) o (util/expected "boolean" code (rawIn/bytes-read raw-in) o))))))

  (getStructCache- [this] (struct-cache! this))
  (getPriorityCache- [this] this)
  (resetCaches [this]
    (when (pos? pcache-len)
      (let [^objects a pcache-arr]
        (dotimes [i pcache-len] (aset a i nil)))
      (set! (.-pcache-len this) 0))
    (when structCache
      (let [^ObjCache sc structCache
            n (.-len sc)
            ^objects a (.-arr sc)]
        (dotimes [i n] (aset a i nil))
        (set! (.-len sc) 0)))
    (when kwCache
      (set! (.-kwCache this) nil)))
  (getHandler- [_this tag]
    (let [handler (get handlers-map tag)]
      (if (nil? handler)
        (throw (ex-info (str "no read handler for tag: " (pr-str tag)) {}))
        handler)))
  (handleStruct- [this tag fields] (handle-struct! this tag fields))
  (readObjects- [this length] (read-objects-array! this length))
  (readClosedList [this]
    (loop [objects (transient [])]
      (let [code (read-byte! this)]
        (if (== code codes/END_COLLECTION)
          (persistent! objects)
          (recur (conj! objects (internalRead this code)))))))
  (readOpenList [this]
    (loop [objects (transient [])]
      (let [code (try (read-byte! this) (catch Exception _ codes/END_COLLECTION))]
        (if (== code codes/END_COLLECTION)
          (persistent! objects)
          (recur (conj! objects (internalRead this code)))))))
  (readAndCacheObject- [this cache] (read-and-cache-obj! this cache))
  (lookupCache [this cache index] (lookup-cache-obj! this cache index))
  (validateFooter [this]
    (let [calculated-length (rawIn/bytes-read raw-in)
          magic-from-stream (rawIn/read-int32! raw-in)]
      (validateFooter this calculated-length magic-from-stream)))
  (validateFooter [this calculated-length magic-from-stream]
    (if-not (== magic-from-stream codes/FOOTER_MAGIC)
      (throw (ex-info (str "Invalid footer magic, expected " codes/FOOTER_MAGIC " got " magic-from-stream) {}))
      (let [length-from-stream (rawIn/read-int32! raw-in)]
        (if-not (== length-from-stream calculated-length)
          (throw (ex-info (str "Invalid footer length, expected " calculated-length " got " length-from-stream) {}))
          (do
            (rawIn/validate-checksum! raw-in)
            (resetCaches this)))))))

(defn- read-byte! [^FressianReader rdr]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-u8! br)
    (rawIn/read-byte! (.-raw-in rdr))))

(defn- read-int16! [^FressianReader rdr]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-u16! br)
    (rawIn/read-int16! (.-raw-in rdr))))

(defn- read-int24! [^FressianReader rdr]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-u24! br)
    (rawIn/read-int24! (.-raw-in rdr))))

(defn- read-int32! [^FressianReader rdr]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-u32! br)
    (rawIn/read-int32! (.-raw-in rdr))))

(defn- read-int40! [^FressianReader rdr]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-u40! br)
    (rawIn/read-int40! (.-raw-in rdr))))

(defn- read-int48! [^FressianReader rdr]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-u48! br)
    (rawIn/read-int48! (.-raw-in rdr))))

(defn- read-int64! [^FressianReader rdr]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-i64! br)
    (rawIn/read-int64! (.-raw-in rdr))))

(defn- read-double-raw! [^FressianReader rdr]
  (if-let [br (.-fast-br rdr)]
    (Double/longBitsToDouble (buf/br-read-i64! br))
    (rawIn/read-double! (.-raw-in rdr))))

(defn- read-float-raw! [^FressianReader rdr]
  (if-let [br (.-fast-br rdr)]
    (Float/intBitsToFloat (unchecked-int (buf/br-read-u32! br)))
    (rawIn/read-float! (.-raw-in rdr))))

(defn- read-fully! [^FressianReader rdr length]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-bytes! br length)
    (rawIn/read-fully! (.-raw-in rdr) length)))

(defn- read-utf8! [^FressianReader rdr length]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-utf8! br length)
    (rawIn/read-utf8! (.-raw-in rdr) length)))

(defn read-object!
  "Direct non-protocol readObject for FressianReader."
  [^FressianReader rdr]
  (internalRead rdr (read-byte! rdr)))

(defn- read-int! [^FressianReader rdr]
  (internalReadInt rdr (read-byte! rdr)))

(defn- read-count! [^FressianReader rdr]
  (let [code (read-byte! rdr)]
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

(defn- pcache-reserve! ^long [^FressianReader rdr]
  (let [n (.-pcache-len rdr)
        ^objects arr (or (.-pcache-arr rdr)
                         (let [a (object-array 32)]
                           (set! (.-pcache-arr rdr) a)
                           a))
        ^objects arr (if (== n (alength arr))
                       (let [bigger (object-array (* 2 n))]
                         (System/arraycopy arr 0 bigger 0 n)
                         (set! (.-pcache-arr rdr) bigger)
                         bigger)
                       arr)]
    (aset arr n UNDER_CONSTRUCTION)
    (set! (.-pcache-len rdr) (inc n))
    n))

(defn- pcache-get! [^FressianReader rdr index]
  (if (< index (.-pcache-len rdr))
    (let [^objects arr (.-pcache-arr rdr)
          o (aget arr index)]
      (if (identical? o UNDER_CONSTRUCTION)
        (throw (ex-info "Unable to resolve circular reference in cache" {}))
        o))
    (throw (ex-info (str "Requested object beyond end of cache at " index) {}))))

(defn- read-and-cache-priority! [^FressianReader rdr]
  (let [idx (pcache-reserve! rdr)
        code (read-byte! rdr)
        o (cond
            (and (>= code codes/STRING_PACKED_LENGTH_START)
                 (< code codes/STRING_PACKED_LENGTH_END))
            (read-utf8! rdr (- code codes/STRING_PACKED_LENGTH_START))

            (== code codes/STRING)
            (read-utf8! rdr (read-count! rdr))

            :else
            (internalRead rdr code))
        ^objects arr (.-pcache-arr rdr)]
    (aset arr idx o)
    o))

(defn- read-and-cache-obj! [^FressianReader rdr cache]
  (if (identical? cache rdr)
    (read-and-cache-priority! rdr)
    (let [^ObjCache c cache
          idx (obj-cache-add! c UNDER_CONSTRUCTION)
          o (read-object! rdr)
          ^objects arr (.-arr c)]
      (aset arr idx o)
      o)))

(defn- lookup-cache-obj! [^FressianReader rdr cache index]
  (if (identical? cache rdr)
    (pcache-get! rdr index)
    (obj-cache-get! cache index)))

(defn- read-objects-array! [^FressianReader rdr length]
  (let [^objects objects (object-array length)]
    (loop [i 0]
      (when (< i length)
        (aset objects i (read-object! rdr))
        (recur (inc i))))
    objects))

(defn- handle-struct! [^FressianReader rdr tag fields]
  (let [handler (get (.-handlers-map rdr) tag)]
    (if (nil? handler)
      (TaggedObject. tag (read-objects-array! rdr fields))
      (handler rdr tag fields))))

(defn internalReadString [rdr length]
  (read-utf8! rdr length))

(defn readUTF8
  [rdr]
  (read-utf8! rdr (read-count! rdr)))

(defn internalReadDouble [rdr code]
  (cond
    (== code codes/DOUBLE) (read-double-raw! rdr)
    (== code codes/DOUBLE_0) 0.0
    (== code codes/DOUBLE_1) 1.0
    :else
    (let [o (internalRead rdr code)]
      (if (number? o)
        o
        (util/expected "double" code (rawIn/bytes-read (.-raw-in rdr)) o)))))

(defn internalReadInt
  [rdr code]
  (cond
    (<= 0x00 code 0x3F)
    code

    (<= 0x40 code 0x5F)
    (+ (* (- code codes/INT_PACKED_2_ZERO) 256) (read-byte! rdr))

    (<= 0x60 code 0x6F)
    (+ (* (- code codes/INT_PACKED_3_ZERO) 65536) (read-int16! rdr))

    (<= 0x70 code 0x73)
    (+ (* (- code codes/INT_PACKED_4_ZERO) 16777216) (read-int24! rdr))

    (<= 0x74 code 0x77)
    (+ (* (- code codes/INT_PACKED_5_ZERO) 4294967296) (read-int32! rdr))

    (<= 0x78 code 0x7B)
    (+ (* (- code codes/INT_PACKED_6_ZERO) 1099511627776) (read-int40! rdr))

    (<= 0x7C code 0x7F)
    (+ (* (- code codes/INT_PACKED_7_ZERO) 281474976710656) (read-int48! rdr))

    (== code 0xFF) -1

    (== code codes/INT)
    (read-int64! rdr)

    :else
    (let [o (internalRead rdr code)]
      (if (number? o) o
        (util/expected "i64" code (rawIn/bytes-read (.-raw-in rdr)) o)))))

(defn internalReadList [rdr length]
  (loop [i 0 v (transient [])]
    (if (< i length)
      (recur (inc i) (conj! v (read-object! rdr)))
      (persistent! v))))

(defn internalReadBytes
  "called on codes/BYTES"
  [rdr length]
  (read-fully! rdr length))

(defn internalReadChunkedBytes
  "called on codes/BYTES_CHUNK"
  [rdr]
  (loop [chunks [] code codes/BYTES_CHUNK]
    (if (== code codes/BYTES_CHUNK)
      (let [cnt (read-count! rdr)]
        (recur (conj chunks (internalReadBytes rdr cnt)) (read-byte! rdr)))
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
  (let [sb (StringBuilder. ^String (read-utf8! rdr length))]
    (loop []
      (let [code (read-byte! rdr)]
        (cond
          (<= codes/STRING_PACKED_LENGTH_START code (+ codes/STRING_PACKED_LENGTH_START 7))
          (.append sb ^String (read-utf8! rdr (- code codes/STRING_PACKED_LENGTH_START)))

          (== code codes/STRING)
          (.append sb ^String (read-utf8! rdr (read-count! rdr)))

          (== code codes/STRING_CHUNK)
          (do (.append sb ^String (read-utf8! rdr (read-count! rdr)))
              (recur))

          :else
          (util/expected "chunked string" code (rawIn/bytes-read (.-raw-in rdr))))))
    (.toString sb)))

(defn internalRead [^FressianReader rdr code]
  (if (< code 0x80)
    ;; packed 1..7-byte integers (0x00..0x7F)
    (internalReadInt rdr code)
    (if (< code 0xA0)
      ;; packed priority cache (0x80..0x9F)
      (pcache-get! rdr (- code codes/PRIORITY_CACHE_PACKED_START))
      (if (< code 0xD0)
        (if (< code 0xC0)
          ;; 0xA0..0xBF: struct cache packed, typed arrays, UTF8
          (cond
            (< code codes/STRUCT_CACHE_PACKED_END)
            (let [^StructType st (obj-cache-get! (struct-cache! rdr) (- code codes/STRUCT_CACHE_PACKED_START))]
              (handle-struct! rdr (.-tag st) (.-fields st)))

            (== code codes/DOUBLE_ARRAY) (handle-struct! rdr "double[]" 2)
            (== code codes/LONG_ARRAY) (handle-struct! rdr "long[]" 2)
            (== code codes/INT_ARRAY) (handle-struct! rdr "int[]" 2)
            (== code codes/FLOAT_ARRAY) (handle-struct! rdr "float[]" 2)
            (== code codes/BOOLEAN_ARRAY) (handle-struct! rdr "boolean[]" 2)
            (== code codes/OBJECT_ARRAY) (handle-struct! rdr "Object[]" 2)
            (== code codes/UTF8) (readUTF8 rdr)

            :else
            (throw (ex-info (str "unmatched code: " code) {:code code})))
          ;; 0xC0..0xCF: core struct tags & priority cache ops
          (cond
            (== code codes/KEY)
            (if (.-default-core? rdr) (read-keyword! rdr) (handle-struct! rdr "key" 2))

            (== code codes/PUT_PRIORITY_CACHE)
            (read-and-cache-priority! rdr)

            (== code codes/MAP)
            (if (.-default-core? rdr) (read-map! rdr) (handle-struct! rdr "map" 1))

            (== code codes/_UUID)
            (if (.-default-core? rdr) (read-uuid! rdr) (handle-struct! rdr "uuid" 2))

            (== code codes/INST)
            (if (.-default-core? rdr) (read-inst! rdr) (handle-struct! rdr "inst" 1))

            (== code codes/SET)
            (if (.-default-core? rdr) (read-set! rdr) (handle-struct! rdr "set" 1))

            (== code codes/SYM)
            (if (.-default-core? rdr) (read-symbol! rdr) (handle-struct! rdr "sym" 2))

            (== code codes/GET_PRIORITY_CACHE)
            (pcache-get! rdr (read-count! rdr))

            (== code codes/FOOTER)
            (let [calculated-length (dec (rawIn/bytes-read (.-raw-in rdr)))
                  magic (+ (* codes/FOOTER 16777216) (read-int24! rdr))]
              (validateFooter rdr calculated-length magic)
              (read-object! rdr))

            (== code codes/REGEX) (handle-struct! rdr "regex" 1)
            (== code codes/URI) (handle-struct! rdr "uri" 1)
            (== code codes/BIGINT) (handle-struct! rdr "bigint" 1)
            (== code codes/BIGDEC) (handle-struct! rdr "bigdec" 2)
            (== code codes/ERROR) (read-object! rdr)

            :else
            (throw (ex-info (str "unmatched code: " code) {:code code}))))
        (if (< code 0xF0)
          ;; 0xD0..0xEF: strings, lists, bytes, structtype
          (cond
            (and (>= code codes/STRING_PACKED_LENGTH_START) (< code codes/STRING_PACKED_LENGTH_END))
            (read-utf8! rdr (- code codes/STRING_PACKED_LENGTH_START))

            (== code codes/STRING)
            (read-utf8! rdr (read-count! rdr))

            (and (>= code codes/LIST_PACKED_LENGTH_START) (< code codes/LIST_PACKED_LENGTH_END))
            (internalReadList rdr (- code codes/LIST_PACKED_LENGTH_START))

            (== code codes/LIST)
            (internalReadList rdr (read-count! rdr))

            (< code codes/BYTES_PACKED_LENGTH_END)
            (read-fully! rdr (- code codes/BYTES_PACKED_LENGTH_START))

            (== code codes/BYTES)
            (read-fully! rdr (read-count! rdr))

            (== code codes/STRUCTTYPE)
            (let [tag (read-object! rdr)
                  n-fields (read-count! rdr)]
              (obj-cache-add! (struct-cache! rdr) (StructType. tag n-fields))
              (handle-struct! rdr tag n-fields))

            (== code codes/BYTES_CHUNK)
            (internalReadChunkedBytes rdr)

            (== code codes/STRING_CHUNK)
            (internalReadChunkedString rdr (read-count! rdr))

            (== code codes/BEGIN_CLOSED_LIST)
            (let [handler (getHandler- rdr "list")]
              (handler (readClosedList rdr)))

            (== code codes/BEGIN_OPEN_LIST)
            (let [handler (getHandler- rdr "list")]
              (handler (readOpenList rdr)))

            :else
            (throw (ex-info (str "unmatched code: " code) {:code code})))
          ;; 0xF0..0xFF: primitives, struct, reset
          (cond
            (== code codes/DOUBLE) (read-double-raw! rdr)
            (== code codes/NULL) nil
            (== code codes/TRUE) true
            (== code codes/FALSE) false
            (== code codes/INT) (read-int64! rdr)
            (== code codes/DOUBLE_0) 0.0
            (== code codes/DOUBLE_1) 1.0
            (== code 0xFF) -1
            (== code codes/FLOAT) (read-float-raw! rdr)

            (== code codes/STRUCT)
            (let [^StructType st (obj-cache-get! (struct-cache! rdr) (read-count! rdr))]
              (handle-struct! rdr (.-tag st) (.-fields st)))

            (== code codes/RESET_CACHES)
            (do (resetCaches rdr) (read-object! rdr))

            :else
            (throw (ex-info (str "unmatched code: " code) {:code code}))))))))

(defn- read-set-entries [^FressianReader rdr len]
  (loop [i 0 s (transient #{})]
    (if (< i len)
      (recur (inc i) (conj! s (read-object! rdr)))
      (persistent! s))))

(defn- read-set! [^FressianReader rdr]
  (let [code (read-byte! rdr)]
    (cond
      (and (>= code codes/LIST_PACKED_LENGTH_START)
           (< code codes/LIST_PACKED_LENGTH_END))
      (read-set-entries rdr (- code codes/LIST_PACKED_LENGTH_START))

      (== code codes/LIST)
      (read-set-entries rdr (read-count! rdr))

      :else
      (into #{} (internalRead rdr code)))))

(defn readSet [rdr _ _]
  (read-set! rdr))

(def ^:private array-map-cutoff
  "clojure.data.fressian's map read handler builds a PersistentArrayMap when
  the flat key/value list is shorter than 16 -- fewer than 8 entries -- and a
  PersistentHashMap at or above it. Matched exactly so a map read off the wire
  has the same type, and so the same iteration order, as it does on the JVM."
  16)

(defn- build-map [kvs]
  (if (< (count kvs) array-map-cutoff)
    (apply array-map kvs)
    (apply hash-map kvs)))

(defn- read-map-entries [^FressianReader rdr len]
  (let [pairs (quot len 2)]
    (if (zero? pairs)
      {}
      (let [init (if (< len array-map-cutoff)
                   (transient {})
                   (transient clojure.lang.PersistentHashMap/EMPTY))]
        (if-not *keywordize-keys*
          (loop [i 0 m init]
            (if (< i pairs)
              (let [k (read-object! rdr)
                    v (read-object! rdr)]
                (recur (inc i) (assoc! m k v)))
              (persistent! m)))
          (loop [i 0 m init]
            (if (< i pairs)
              (let [k (read-object! rdr)
                    k (if (string? k) (keyword k) k)
                    v (read-object! rdr)]
                (recur (inc i) (assoc! m k v)))
              (persistent! m))))))))

(defn- read-map! [^FressianReader rdr]
  (let [code (read-byte! rdr)]
    (cond
      (and (>= code codes/LIST_PACKED_LENGTH_START)
           (< code codes/LIST_PACKED_LENGTH_END))
      (let [len (- code codes/LIST_PACKED_LENGTH_START)]
        (if (even? len)
          (read-map-entries rdr len)
          (build-map (internalReadList rdr len))))

      (== code codes/LIST)
      (let [len (read-count! rdr)]
        (if (even? len)
          (read-map-entries rdr len)
          (build-map (internalReadList rdr len))))

      :else
      (let [kvs (internalRead rdr code)]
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
    (if-let [^fress.impl.buffer.BufferReader br (.-fast-br rdr)]
      (loop [i 0]
        (when (< i length)
          (let [code (buf/br-read-u8! br)
                v (if (== code codes/FLOAT)
                    (Float/intBitsToFloat (unchecked-int (buf/br-read-u32! br)))
                    (let [o (internalRead rdr code)]
                      (if (number? o) o (util/expected "float" code (rawIn/bytes-read (.-raw-in rdr)) o))))]
            (aset arr i (float v))
            (recur (inc i)))))
      (dotimes [i length] (aset arr i (float (readFloat rdr)))))
    arr))

(defn readDoubleArray [^FressianReader rdr _ _]
  (let [length (read-int! rdr)
        ^doubles arr (double-array length)]
    (if-let [^fress.impl.buffer.BufferReader br (.-fast-br rdr)]
      (loop [i 0]
        (when (< i length)
          (let [code (buf/br-read-u8! br)
                v (cond
                    (== code codes/DOUBLE) (Double/longBitsToDouble (buf/br-read-i64! br))
                    (== code codes/DOUBLE_0) 0.0
                    (== code codes/DOUBLE_1) 1.0
                    :else (double (internalReadDouble rdr code)))]
            (aset arr i v)
            (recur (inc i)))))
      (dotimes [i length] (aset arr i (double (internalReadDouble rdr (read-byte! rdr))))))
    arr))

(defn readObjectArray [^FressianReader rdr _ _]
  (let [length (read-int! rdr)
        ^objects arr (object-array length)]
    (loop [i 0]
      (when (< i length)
        (aset arr i (read-object! rdr))
        (recur (inc i))))
    arr))

(defn readBooleanArray [^FressianReader rdr _ _]
  (let [length (read-int! rdr)
        ^booleans arr (boolean-array length)]
    (loop [i 0]
      (when (< i length)
        (let [code (read-byte! rdr)
              v (cond
                  (== code codes/TRUE) true
                  (== code codes/FALSE) false
                  :else
                  (let [o (internalRead rdr code)]
                    (if (boolean? o) o (util/expected "boolean" code (rawIn/bytes-read (.-raw-in rdr)) o))))]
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

(defn- read-uuid! [^FressianReader rdr]
  (if-let [^fress.impl.buffer.BufferReader br (.-fast-br rdr)]
    (let [code (buf/br-read-u8! br)]
      (if (== code codes/BYTES)
        (let [len-code (buf/br-read-u8! br)
              len (if (<= len-code 0x3F) len-code (internalReadInt rdr len-code))]
          (if (== len 16)
            (let [msb (buf/br-read-i64! br)
                  lsb (buf/br-read-i64! br)]
              (java.util.UUID. msb lsb))
            (throw (ex-info (str "invalid UUID buffer size:" len) {}))))
        (let [^bytes bytes (internalRead rdr code)]
          (when-not (== (alength bytes) 16)
            (throw (ex-info (str "invalid UUID buffer size:" (alength bytes)) {})))
          (java.util.UUID. (bytes->long bytes 0) (bytes->long bytes 8)))))
    (let [code (read-byte! rdr)]
      (if (== code codes/BYTES)
        (let [len (read-count! rdr)]
          (if (== len 16)
            (let [msb (read-int64! rdr)
                  lsb (read-int64! rdr)]
              (java.util.UUID. msb lsb))
            (throw (ex-info (str "invalid UUID buffer size:" len) {}))))
        (let [^bytes bytes (internalRead rdr code)]
          (when-not (== (alength bytes) 16)
            (throw (ex-info (str "invalid UUID buffer size:" (alength bytes)) {})))
          (java.util.UUID. (bytes->long bytes 0) (bytes->long bytes 8)))))))

(defn readUUID [rdr _ _]
  (read-uuid! rdr))

(defn readRegex [rdr _ _]
  (re-pattern (read-object! rdr)))

(defn readUri [rdr _ _]
  (java.net.URI. (read-object! rdr)))

(defn- read-inst! [^FressianReader rdr]
  (java.util.Date. (long (read-int! rdr))))

(defn readInst [rdr _ _]
  (read-inst! rdr))

(defn- ensure-kw-cache! ^KwCache [^FressianReader rdr]
  (or (.-kwCache rdr)
      (let [^ints ns-idx (int-array 32)]
        (dotimes [i 32] (aset ns-idx i -2))
        (let [kc (KwCache. ns-idx (object-array 32))]
          (set! (.-kwCache rdr) kc)
          kc))))

(defn- read-keyword! [^FressianReader rdr]
  (let [c1 (read-byte! rdr)]
    (cond
      (== c1 codes/NULL)
      (let [c2 (read-byte! rdr)]
        (cond
          (== c2 codes/PUT_PRIORITY_CACHE)
          (keyword nil (read-and-cache-priority! rdr))

          (and (>= c2 codes/PRIORITY_CACHE_PACKED_START)
               (< c2 codes/PRIORITY_CACHE_PACKED_END))
          (let [name-slot (- c2 codes/PRIORITY_CACHE_PACKED_START)
                kc (ensure-kw-cache! rdr)
                ^ints ns-idx (.-ns-idx kc)
                ^objects kw-arr (.-kws kc)]
            (if (== (aget ns-idx name-slot) -1)
              (aget kw-arr name-slot)
              (let [name-str (pcache-get! rdr name-slot)
                    kw (keyword nil name-str)]
                (when (string? name-str)
                  (aset ns-idx name-slot -1)
                  (aset kw-arr name-slot kw))
                kw)))

          :else
          (keyword nil (internalRead rdr c2))))

      (and (>= c1 codes/PRIORITY_CACHE_PACKED_START)
           (< c1 codes/PRIORITY_CACHE_PACKED_END))
      (let [ns-slot (- c1 codes/PRIORITY_CACHE_PACKED_START)
            c2 (read-byte! rdr)]
        (cond
          (and (>= c2 codes/PRIORITY_CACHE_PACKED_START)
               (< c2 codes/PRIORITY_CACHE_PACKED_END))
          (let [name-slot (- c2 codes/PRIORITY_CACHE_PACKED_START)
                kc (ensure-kw-cache! rdr)
                ^ints ns-idx (.-ns-idx kc)
                ^objects kw-arr (.-kws kc)]
            (if (== (aget ns-idx name-slot) ns-slot)
              (aget kw-arr name-slot)
              (let [ns-str (pcache-get! rdr ns-slot)
                    name-str (pcache-get! rdr name-slot)
                    kw (keyword ns-str name-str)]
                (when (and (or (nil? ns-str) (string? ns-str)) (string? name-str))
                  (aset ns-idx name-slot ns-slot)
                  (aset kw-arr name-slot kw))
                kw)))

          (== c2 codes/PUT_PRIORITY_CACHE)
          (let [ns-str (pcache-get! rdr ns-slot)]
            (keyword ns-str (read-and-cache-priority! rdr)))

          :else
          (keyword (pcache-get! rdr ns-slot) (internalRead rdr c2))))

      (== c1 codes/PUT_PRIORITY_CACHE)
      (let [ns-str (read-and-cache-priority! rdr)
            c2 (read-byte! rdr)
            name-str (if (== c2 codes/PUT_PRIORITY_CACHE)
                       (read-and-cache-priority! rdr)
                       (internalRead rdr c2))]
        (keyword ns-str name-str))

      :else
      (let [ns-str (internalRead rdr c1)
            name-str (read-object! rdr)]
        (keyword ns-str name-str)))))

(defn readKeyword [rdr _ _]
  (read-keyword! rdr))

(defn- read-symbol! [^FressianReader rdr]
  (symbol (read-object! rdr) (read-object! rdr)))

(defn readSymbol [rdr _ _]
  (read-symbol! rdr))

(defn readRecord [rdr tag component-count name->map-ctor]
  (let [rname (read-object! rdr)
        rmap (read-object! rdr)]
    (if-let [rcons (get name->map-ctor (name rname))]
      (rcons rmap)
      (TaggedObject. "record" [rname rmap]))))

(defn readBigInt
  [rdr _ _]
  (bn/bytes->bigint (read-object! rdr)))

(defn readBigDecimal
  "BIGDEC (0xC7) carries two fields: the unscaled value as bytes (a bigint) and
   an integer scale. Value = unscaled x 10^-scale. Mirrors JVM Fressian's default
   BigDecimal read; returns a fress.impl.bigdec/Bigdec."
  [rdr _ _]
  (let [unscaled (bn/bytes->bigint (read-object! rdr))
        scale (read-object! rdr)]
    (bd/->Bigdec unscaled scale)))

(defn readChar
  [rdr _ _]
  (char (read-object! rdr)))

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
      (let [br (buf/->BufferReader in off (alength ^bytes in) off)
            raw-in (rawIn/->RawInput br nil true)]
        (FressianReader. raw-in br eff-map default-core? nil 0 nil nil))
      (let [raw-in (rawIn/raw-input in off checksum?)
            fast-br (when (and (not checksum?)
                               (instance? fress.impl.raw_input.RawInput raw-in)
                               (.-br? ^fress.impl.raw_input.RawInput raw-in))
                      (.-in ^fress.impl.raw_input.RawInput raw-in))]
        (FressianReader. raw-in fast-br eff-map default-core? nil 0 nil nil)))))

(defn reader
  [in & {:keys [handlers checksum? offset name->map-ctor]
         :or {handlers nil, checksum? false}}]
  (reader* in handlers checksum? offset name->map-ctor))
