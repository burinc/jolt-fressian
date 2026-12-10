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

(declare internalRead internalReadInt)

(defn- read-byte! [rdr]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-u8! br)
    (rawIn/read-byte! (.-raw-in rdr))))

(defn- read-int16! [rdr]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-u16! br)
    (rawIn/read-int16! (.-raw-in rdr))))

(defn- read-int24! [rdr]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-u24! br)
    (rawIn/read-int24! (.-raw-in rdr))))

(defn- read-int32! [rdr]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-u32! br)
    (rawIn/read-int32! (.-raw-in rdr))))

(defn- read-int40! [rdr]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-u40! br)
    (rawIn/read-int40! (.-raw-in rdr))))

(defn- read-int48! [rdr]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-u48! br)
    (rawIn/read-int48! (.-raw-in rdr))))

(defn- read-int64! [rdr]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-i64! br)
    (rawIn/read-int64! (.-raw-in rdr))))

(defn- read-double-raw! [rdr]
  (if-let [br (.-fast-br rdr)]
    (Double/longBitsToDouble (buf/br-read-i64! br))
    (rawIn/read-double! (.-raw-in rdr))))

(defn- read-float-raw! [rdr]
  (if-let [br (.-fast-br rdr)]
    (Float/intBitsToFloat (unchecked-int (buf/br-read-u32! br)))
    (rawIn/read-float! (.-raw-in rdr))))

(defn- read-fully! [rdr length]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-bytes! br length)
    (rawIn/read-fully! (.-raw-in rdr) length)))

(defn- read-utf8! [rdr length]
  (if-let [br (.-fast-br rdr)]
    (buf/br-read-utf8! br length)
    (rawIn/read-utf8! (.-raw-in rdr) length)))

(defn read-object!
  "Direct non-protocol readObject for FressianReader."
  [rdr]
  (internalRead rdr (read-byte! rdr)))

(defn- read-int! [rdr]
  (internalReadInt rdr (read-byte! rdr)))

(defn- read-count! [rdr]
  (let [i (internalReadInt rdr (read-byte! rdr))]
    (when (or (< i util/i32_MIN_VALUE) (< util/i32_MAX_VALUE i))
      (throw (ex-info (str "value " i " out of range for i32") {})))
    i))

(defn- priority-cache! ^java.util.ArrayList [rdr]
  (or (.-priorityCache rdr)
      (let [c (java.util.ArrayList.)]
        (set! (.-priorityCache rdr) c)
        c)))

(defn- struct-cache! ^java.util.ArrayList [rdr]
  (or (.-structCache rdr)
      (let [c (java.util.ArrayList.)]
        (set! (.-structCache rdr) c)
        c)))

(defn- read-and-cache! [rdr ^java.util.ArrayList cache]
  (let [index (.size cache)
        _ (.add cache UNDER_CONSTRUCTION)
        o (read-object! rdr)]
    (.set cache index o)
    o))

(defn- lookup-cache! [^java.util.ArrayList cache index]
  (if (< index (.size cache))
    (let [o (.get cache index)]
      (if (identical? o UNDER_CONSTRUCTION)
        (throw (ex-info "Unable to resolve circular reference in cache" {}))
        o))
    (throw (ex-info (str "Requested object beyond end of cache at " index) {}))))

(defn- read-objects-array! [rdr length]
  (let [objects (object-array length)]
    (loop [i 0]
      (when (< i length)
        (aset objects i (read-object! rdr))
        (recur (inc i))))
    objects))

(defn- handle-struct! [rdr tag fields]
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
    (bit-or (bit-shift-left (- code codes/INT_PACKED_2_ZERO) 8) (read-byte! rdr))

    (<= 0x60 code 0x6F)
    (bit-or (bit-shift-left (- code codes/INT_PACKED_3_ZERO) 16) (read-int16! rdr))

    (<= 0x70 code 0x73)
    (bit-or (bit-shift-left (- code codes/INT_PACKED_4_ZERO) 24) (read-int24! rdr))

    (<= 0x74 code 0x77)
    (bit-or (bit-shift-left (- code codes/INT_PACKED_5_ZERO) 32) (read-int32! rdr))

    (<= 0x78 code 0x7B)
    (bit-or (bit-shift-left (- code codes/INT_PACKED_6_ZERO) 40) (read-int40! rdr))

    (<= 0x7C code 0x7F)
    (bit-or (bit-shift-left (- code codes/INT_PACKED_7_ZERO) 48) (read-int48! rdr))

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

(defn internalRead [rdr code]
  (if (< code 0x80)
    ;; packed 1..7-byte integers (0x00..0x7F)
    (internalReadInt rdr code)
    (if (< code 0xA0)
      ;; packed priority cache (0x80..0x9F)
      (lookup-cache! (priority-cache! rdr) (- code codes/PRIORITY_CACHE_PACKED_START))
      (cond
        ;; most frequent codes first
        (== code codes/KEY)
        (if-let [h (.-h-key rdr)] (h rdr "key" 2) (handle-struct! rdr "key" 2))

        (and (>= code codes/STRING_PACKED_LENGTH_START) (< code codes/STRING_PACKED_LENGTH_END))
        (read-utf8! rdr (- code codes/STRING_PACKED_LENGTH_START))

        (== code codes/STRING)
        (read-utf8! rdr (read-count! rdr))

        (== code codes/PUT_PRIORITY_CACHE)
        (read-and-cache! rdr (priority-cache! rdr))

        (== code codes/NULL)
        nil

        (== code codes/MAP)
        (if-let [h (.-h-map rdr)] (h rdr "map" 1) (handle-struct! rdr "map" 1))

        (and (>= code codes/LIST_PACKED_LENGTH_START) (< code codes/LIST_PACKED_LENGTH_END))
        (internalReadList rdr (- code codes/LIST_PACKED_LENGTH_START))

        (== code codes/LIST)
        (internalReadList rdr (read-count! rdr))

        (== code codes/DOUBLE)
        (read-double-raw! rdr)

        (== code codes/TRUE)
        true

        (== code codes/FALSE)
        false

        (== code codes/_UUID)
        (if-let [h (.-h-uuid rdr)] (h rdr "uuid" 2) (handle-struct! rdr "uuid" 2))

        (== code codes/INST)
        (if-let [h (.-h-inst rdr)] (h rdr "inst" 1) (handle-struct! rdr "inst" 1))

        (== code codes/SET)
        (if-let [h (.-h-set rdr)] (h rdr "set" 1) (handle-struct! rdr "set" 1))

        (== code codes/SYM)
        (if-let [h (.-h-sym rdr)] (h rdr "sym" 2) (handle-struct! rdr "sym" 2))

        (== code codes/GET_PRIORITY_CACHE)
        (lookup-cache! (priority-cache! rdr) (read-count! rdr))

        (== code 0xFF)
        -1

        (== code codes/INT)
        (read-int64! rdr)

        (== code codes/DOUBLE_0)
        0.0

        (== code codes/DOUBLE_1)
        1.0

        (== code codes/FLOAT)
        (read-float-raw! rdr)

        (and (>= code codes/BYTES_PACKED_LENGTH_START) (< code codes/BYTES_PACKED_LENGTH_END))
        (read-fully! rdr (- code codes/BYTES_PACKED_LENGTH_START))

        (== code codes/BYTES)
        (read-fully! rdr (read-count! rdr))

        (== code codes/BYTES_CHUNK)
        (internalReadChunkedBytes rdr)

        (== code codes/STRING_CHUNK)
        (internalReadChunkedString rdr (read-count! rdr))

        (and (>= code codes/STRUCT_CACHE_PACKED_START) (< code codes/STRUCT_CACHE_PACKED_END))
        (let [struct-type (lookup-cache! (struct-cache! rdr) (- code codes/STRUCT_CACHE_PACKED_START))]
          (handle-struct! rdr (.-tag ^StructType struct-type) (.-fields ^StructType struct-type)))

        (== code codes/STRUCTTYPE)
        (let [tag (read-object! rdr)
              n-fields (read-count! rdr)]
          (.add (struct-cache! rdr) (StructType. tag n-fields))
          (handle-struct! rdr tag n-fields))

        (== code codes/STRUCT)
        (let [struct-type (lookup-cache! (struct-cache! rdr) (read-count! rdr))]
          (handle-struct! rdr (.-tag ^StructType struct-type) (.-fields ^StructType struct-type)))

        (== code codes/BEGIN_CLOSED_LIST)
        (let [handler (getHandler- rdr "list")]
          (handler (readClosedList rdr)))

        (== code codes/BEGIN_OPEN_LIST)
        (let [handler (getHandler- rdr "list")]
          (handler (readOpenList rdr)))

        (== code codes/FOOTER)
        (let [calculated-length (dec (rawIn/bytes-read (.-raw-in rdr)))
              magic (+ (bit-shift-left codes/FOOTER 24) (read-int24! rdr))]
          (validateFooter rdr calculated-length magic)
          (read-object! rdr))

        (== code codes/REGEX) (handle-struct! rdr "regex" 1)
        (== code codes/URI) (handle-struct! rdr "uri" 1)
        (== code codes/BIGINT) (handle-struct! rdr "bigint" 1)
        (== code codes/BIGDEC) (handle-struct! rdr "bigdec" 2)
        (== code codes/INT_ARRAY) (handle-struct! rdr "int[]" 2)
        (== code codes/LONG_ARRAY) (handle-struct! rdr "long[]" 2)
        (== code codes/FLOAT_ARRAY) (handle-struct! rdr "float[]" 2)
        (== code codes/DOUBLE_ARRAY) (handle-struct! rdr "double[]" 2)
        (== code codes/BOOLEAN_ARRAY) (handle-struct! rdr "boolean[]" 2)
        (== code codes/OBJECT_ARRAY) (handle-struct! rdr "Object[]" 2)

        (== code codes/UTF8)
        (readUTF8 rdr)

        (== code codes/ERROR)
        (read-object! rdr)

        (== code codes/RESET_CACHES)
        (do (resetCaches rdr) (read-object! rdr))

        :else
        (throw (ex-info (str "unmatched code: " code) {:code code}))))))

(deftype FressianReader [in raw-in fast-br handlers-map lookup
                         h-map h-set h-key h-sym h-uuid h-inst
                         ^:unsynchronized-mutable priorityCache
                         ^:unsynchronized-mutable structCache
                         ^:unsynchronized-mutable kwNsIdx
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
  (getPriorityCache- [this] (priority-cache! this))
  (resetCaches [this]
    (when priorityCache (.clear ^java.util.ArrayList priorityCache))
    (when structCache (.clear ^java.util.ArrayList structCache))
    (when kwNsIdx
      (set! (.-kwNsIdx this) nil)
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
  (readAndCacheObject- [this cache] (read-and-cache! this cache))
  (lookupCache [_this cache index] (lookup-cache! cache index))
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

(defn- read-set-entries [rdr len]
  (loop [i 0 s (transient #{})]
    (if (< i len)
      (recur (inc i) (conj! s (read-object! rdr)))
      (persistent! s))))

(defn readSet [rdr _ _]
  (let [code (read-byte! rdr)]
    (cond
      (and (>= code codes/LIST_PACKED_LENGTH_START)
           (< code codes/LIST_PACKED_LENGTH_END))
      (read-set-entries rdr (- code codes/LIST_PACKED_LENGTH_START))

      (== code codes/LIST)
      (read-set-entries rdr (read-count! rdr))

      :else
      (into #{} (internalRead rdr code)))))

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

(defn- read-map-entries [rdr len]
  (let [pairs (bit-shift-right len 1)
        kw? *keywordize-keys*]
    (cond
      (zero? pairs) {}

      (< len array-map-cutoff)
      (loop [i 0 m (transient {})]
        (if (< i pairs)
          (let [k (read-object! rdr)
                k (if (and kw? (string? k)) (keyword k) k)
                v (read-object! rdr)]
            (recur (inc i) (assoc! m k v)))
          (persistent! m)))

      :else
      (let [k0 (read-object! rdr)
            k0 (if (and kw? (string? k0)) (keyword k0) k0)
            v0 (read-object! rdr)]
        (loop [i 1 m (transient (hash-map k0 v0))]
          (if (< i pairs)
            (let [k (read-object! rdr)
                  k (if (and kw? (string? k)) (keyword k) k)
                  v (read-object! rdr)]
              (recur (inc i) (assoc! m k v)))
            (persistent! m)))))))

(defn readMap [rdr _ _]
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

(defn readIntArray [rdr _ _]
  (let [length (read-int! rdr)
        arr (int-array length)]
    (dotimes [i length] (aset arr i (read-int! rdr)))
    arr))

(defn readLongArray [rdr _ _]
  (let [length (read-int! rdr)
        arr (long-array length)]
    (dotimes [i length] (aset arr i (read-int! rdr)))
    arr))

(defn readFloatArray [rdr _ _]
  (let [length (read-int! rdr)
        arr (float-array length)]
    (dotimes [i length] (aset arr i (readFloat rdr)))
    arr))

(defn readDoubleArray [rdr _ _]
  (let [length (read-int! rdr)
        arr (double-array length)]
    (dotimes [i length] (aset arr i (internalReadDouble rdr (read-byte! rdr))))
    arr))

(defn readObjectArray [rdr _ _]
  (let [length (read-int! rdr)
        arr (object-array length)]
    (dotimes [i length] (aset arr i (read-object! rdr)))
    arr))

(defn readBooleanArray [rdr _ _]
  (let [length (read-int! rdr)
        arr (boolean-array length)]
    (dotimes [i length] (aset arr i (readBoolean rdr)))
    arr))

(defn- bytes->long
  "MSB-first signed 64-bit reconstruction from 8 already-read bytes at off —
  same wraparound-is-correct reasoning as fress.impl.raw-input/read-unsigned-msb."
  [^bytes bs off]
  (loop [i 0 acc 0]
    (if (== i 8)
      acc
      (recur (inc i) (+ (bit-shift-left acc 8) (bit-and (aget bs (+ off i)) 0xFF))))))

(defn readUUID [rdr _ _]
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
        (java.util.UUID. (bytes->long bytes 0) (bytes->long bytes 8))))))

(defn readRegex [rdr _ _]
  (re-pattern (read-object! rdr)))

(defn readUri [rdr _ _]
  (java.net.URI. (read-object! rdr)))

(defn readInst [rdr _ _]
  (java.util.Date. (long (read-int! rdr))))

(defn- ensure-kw-cache! [rdr]
  (or (.-kwNsIdx rdr)
      (let [ns-idx (int-array 32)]
        (dotimes [i 32] (aset ns-idx i -2))
        (set! (.-kwNsIdx rdr) ns-idx)
        (set! (.-kwCache rdr) (object-array 32))
        ns-idx)))

(defn readKeyword [rdr _ _]
  (let [c1 (read-byte! rdr)
        ns-slot (cond
                  (== c1 codes/NULL) -1
                  (and (>= c1 codes/PRIORITY_CACHE_PACKED_START)
                       (< c1 codes/PRIORITY_CACHE_PACKED_END))
                  (- c1 codes/PRIORITY_CACHE_PACKED_START)
                  :else -2)]
    (if (>= ns-slot -1)
      (let [c2 (read-byte! rdr)]
        (if (and (>= c2 codes/PRIORITY_CACHE_PACKED_START)
                 (< c2 codes/PRIORITY_CACHE_PACKED_END))
          (let [name-slot (- c2 codes/PRIORITY_CACHE_PACKED_START)
                ns-idx (ensure-kw-cache! rdr)
                kw-arr (.-kwCache rdr)]
            (if (== (aget ns-idx name-slot) ns-slot)
              (aget kw-arr name-slot)
              (let [pc (priority-cache! rdr)
                    ns-str (if (== ns-slot -1) nil (lookup-cache! pc ns-slot))
                    name-str (lookup-cache! pc name-slot)
                    kw (keyword ns-str name-str)]
                (when (and (or (nil? ns-str) (string? ns-str)) (string? name-str))
                  (aset ns-idx name-slot ns-slot)
                  (aset kw-arr name-slot kw))
                kw)))
          (let [ns-str (if (== ns-slot -1)
                         nil
                         (lookup-cache! (priority-cache! rdr) ns-slot))]
            (keyword ns-str (internalRead rdr c2)))))
      (let [ns-str (internalRead rdr c1)
            name-str (read-object! rdr)]
        (keyword ns-str name-str)))))

(defn readSymbol [rdr _ _]
  (symbol (read-object! rdr) (read-object! rdr)))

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
        default-lookup (make-read-lookup default-effective)]
    {:handlers-map handlers-map
     :default-effective default-effective
     :default-lookup default-lookup
     :h-map (get handlers-map "map")
     :h-set (get handlers-map "set")
     :h-key (get handlers-map "key")
     :h-sym (get handlers-map "sym")
     :h-uuid (get handlers-map "uuid")
     :h-inst (get handlers-map "inst")}))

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
  (if (empty? user-handlers)
    (do
      (when (some? user-handlers)
        (assert (valid-user-handlers? user-handlers)))
      default-read-bundle)
    (let [c @read-bundle-cache]
      (if (identical? user-handlers (:last-k c))
        (:last-v c)
        (or (lookup-read-bundle-entry (:entries c) user-handlers)
            (do
              (assert (valid-user-handlers? user-handlers))
              (cache-read-bundle! user-handlers (make-read-bundle user-handlers))))))))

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
        offset (or offset 0)
        checksum? (boolean checksum?)
        eff-map (if (nil? name->map-ctor)
                  (:default-effective bundle)
                  (effective-read-map (:handlers-map bundle) name->map-ctor))
        lookup (if (nil? name->map-ctor)
                 (:default-lookup bundle)
                 (make-read-lookup eff-map))
        raw-in (rawIn/raw-input in offset checksum?)
        fast-br (when (and (not checksum?)
                           (instance? fress.impl.raw_input.RawInput raw-in)
                           (.-br? ^fress.impl.raw_input.RawInput raw-in))
                  (.-in ^fress.impl.raw_input.RawInput raw-in))]
    (FressianReader. in raw-in fast-br eff-map lookup
                     (:h-map bundle) (:h-set bundle) (:h-key bundle)
                     (:h-sym bundle) (:h-uuid bundle) (:h-inst bundle)
                     nil nil nil nil)))

(defn reader
  [in & {:keys [handlers checksum? offset name->map-ctor]
         :or {handlers nil, checksum? false}}]
  (reader* in handlers checksum? offset name->map-ctor))
