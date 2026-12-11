(ns fress.writer
  "Ported from upstream's fress.writer.

  Differences from upstream, beyond the mechanical JS-typed-array -> jolt
  byte-array translation already established in fress.impl.*:

  - writeNumber always writes a non-integer number as DOUBLE, full stop —
    neither upstream's approach nor the originally-intended jolt approach
    survived contact with jolt as it exists today. Upstream guesses
    float-vs-double from the VALUE's magnitude (`(<= f32_MIN_VALUE n
    f32_MAX_VALUE)`), which is lossy (a double like 1.1 that happens to
    fall inside float32's range gets written as a FLOAT, losing precision).
    The plan here was to do better using jolt's `float?`, which correctly
    reports true for a value made via `(float x)` — except it turns out
    `float?` (and `double?`) report true for EVERY floating-point number
    under jolt regardless of how it was made, so there is currently no way
    at all, from portable Clojure code, to tell 1.5 and (float 1.5) apart.
    Given that, always-DOUBLE is the only non-lossy choice available:
    writeFloat is still exposed and used correctly for jolt-fressian's own
    internal float-array element writes (writeFloatArray), just never
    reached through generic writeNumber dispatch. Revisit if jolt ever
    grows a real, distinguishable float type.

  - writeBigInt64/writeBigInt64Array (upstream's 'BigInt that still happens
    to fit in a packed int' dispatch branch) don't exist here at all: a jolt
    long already holds any 64-bit value natively and Fressian's own
    packed-int/BIGINT boundary already lines up with jolt's own long/BigInt
    promotion boundary (see fress.impl.bigint's docstring) — plain
    writeLongArray covers every long, no special BigInt handling needed.

  - writeUUID writes the UUID's two 64-bit halves directly
    (getMostSignificantBits/getLeastSignificantBits -> writeRawInt64 x2)
    instead of upstream's lowercase-hex-regex parse — the same 16 bytes,
    without the string round-trip, and matching how the JVM's own default
    UUID write handler does it.

  - The handler table's collection dispatch is seeded with Clojure's
    INTERFACES (IPersistentMap/IPersistentVector/IPersistentSet/ISeq)
    rather than enumerating concrete classes the way upstream has to
    (PersistentHashMap, PersistentArrayMap, ObjMap, ChunkedSeq, ...) — jolt
    has many concrete implementations behind each of those interfaces
    (array-map, hash-map, sorted-map, ...), and matching on the interface
    is both fewer entries and correct for all of them, including ones
    neither upstream nor this file explicitly names.

  - Primitive array types ([B, [I, [F, [D, [J, [Z, and object arrays) are
    keyed in the handler table by their class NAME (a string) rather than
    the Class object itself: jolt's Class objects for array types have a
    real equals/hashCode bug — `(= (Class/forName \"[B\") (class
    (byte-array 3)))` is false even though both print as `[B` and hash
    equal — so a Class-object key registered at table-build time never
    matches the (different) Class object obtained from an actual value
    later. `.getName` strings compare correctly, so array dispatch in
    build-handler-lookup checks `.isArray` first and looks up by name
    string in that case."
  (:require [clojure.string :as string]
            [fress.impl.buffer :as buf]
            [fress.impl.codes :as codes]
            [fress.impl.ranges :as ranges]
            [fress.impl.raw-output :as rawOut]
            [fress.impl.hopmap :as hop]
            [fress.impl.table :as table]
            [fress.impl.bigint :as bn]
            [fress.impl.bigdec :as bd]
            [fress.util :as util]))

(def ^:dynamic *stringify-keys* false)

(defprotocol IFressianWriter
  (writeNull [this])
  (writeBoolean [this b])
  (writeInt [this i])
  (writeDouble [this d])
  (writeFloat [this f])
  (writeString [this s])
  (writeList [this o])
  (writeBytes [this bs] [this bs offset length])
  (writeFooter [this])
  (clearCaches [this])
  (resetCaches [this])
  (getPriorityCache [this])
  (getStructCache [this])
  (writeTag [this tag componentCount])
  (writeCount [this n])
  (shouldSkipCache- [this o])
  (doWrite- [this tag o handler cache?])
  (writeAs [this tag o] [this tag o cache?])
  (writeObject [this o] [this o cache?])
  (writeCode [this code])
  (beginOpenList [this])
  (beginClosedList [this])
  (endList [this]))

(declare write-byte! write-bytes! write-int48! write-int64! write-double!
         priority-cache! struct-cache! internalWriteInt internalWriteFooter
         defaultWriteString should-skip-cache? do-write! write-via-lookup!
         write-object! write-object-cached! write-list! write-tag!
         writeMap writeSet writeInst writeUUID write-bigint write-named-code!)

(defprotocol IWriterFast
  (writeKeyword- [this kw]))

(deftype KwWriteCache [^objects kws ^ints codes])

(deftype FressianWriter [raw-out fast-bos ^boolean fast-defaults? ^boolean fast-concrete?
                         ^:unsynchronized-mutable priorityCache
                         ^:unsynchronized-mutable structCache
                         ^:unsynchronized-mutable lastNs
                         ^:unsynchronized-mutable ^long lastNsCode
                         ^:unsynchronized-mutable kwCache
                         lookup]
  IWriterFast
  (writeKeyword- [this kw]
    (let [^KwWriteCache kc kwCache]
      (if (and kc
               (let [slot (bit-and (hash kw) 63)]
                 (if (identical? (aget ^objects (.-kws kc) slot) kw)
                   (let [^ints cs (.-codes kc)
                         off (* slot 2)
                         c1 (aget cs off)
                         c2 (aget cs (inc off))]
                     (if fast-bos
                       (buf/fastWrite3 fast-bos codes/KEY c1 c2)
                       (do
                         (rawOut/write-byte! raw-out codes/KEY)
                         (rawOut/write-byte! raw-out c1)
                         (rawOut/write-byte! raw-out c2)))
                     true)
                   false)))
        nil
        (do
          (if fast-bos
            (buf/fastWriteByte fast-bos codes/KEY)
            (rawOut/write-byte! raw-out codes/KEY))
          (let [ns-s (namespace kw)
                pc (or priorityCache
                       (let [c (hop/hopmap 32)]
                         (set! priorityCache c)
                         c))
                c1 (if (nil? ns-s)
                     (do
                       (if fast-bos
                         (buf/fastWriteByte fast-bos codes/NULL)
                         (rawOut/write-byte! raw-out codes/NULL))
                       codes/NULL)
                     (let [lns lastNs]
                       (if (and lns (or (identical? ns-s lns) (.equals ^String lns ns-s)))
                         (let [lc lastNsCode]
                           (if fast-bos
                             (buf/fastWriteByte fast-bos lc)
                             (rawOut/write-byte! raw-out lc))
                           lc)
                         (if (zero? (.length ^String ns-s))
                           (do (defaultWriteString this ns-s) -1)
                           (let [idx (hop/old-index! pc ns-s)]
                             (if (== idx -1)
                               (do
                                 (if fast-bos
                                   (do (buf/fastWriteByte fast-bos codes/PUT_PRIORITY_CACHE)
                                       (when-not (buf/fastWriteString fast-bos ns-s)
                                         (defaultWriteString this ns-s)))
                                   (do (rawOut/write-byte! raw-out codes/PUT_PRIORITY_CACHE)
                                       (defaultWriteString this ns-s)))
                                 (let [assigned (dec (.-count ^fress.impl.hopmap.InterleavedIndexHopMap pc))]
                                   (if (< assigned ranges/PRIORITY_CACHE_PACKED_END)
                                     (let [code (+ codes/PRIORITY_CACHE_PACKED_START assigned)]
                                       (set! lastNs ns-s)
                                       (set! lastNsCode code)
                                       code)
                                     -1)))
                               (if (< idx ranges/PRIORITY_CACHE_PACKED_END)
                                 (let [code (+ codes/PRIORITY_CACHE_PACKED_START idx)]
                                   (if fast-bos
                                     (buf/fastWriteByte fast-bos code)
                                     (rawOut/write-byte! raw-out code))
                                   (set! lastNs ns-s)
                                   (set! lastNsCode code)
                                   code)
                                 (do
                                   (if fast-bos
                                     (buf/fastWriteByte fast-bos codes/GET_PRIORITY_CACHE)
                                     (rawOut/write-byte! raw-out codes/GET_PRIORITY_CACHE))
                                   (internalWriteInt this idx)
                                   -1))))))))
                nm-s (name kw)
                c2 (if (zero? (.length ^String nm-s))
                     (do (defaultWriteString this nm-s) -1)
                     (let [idx (hop/old-index! pc nm-s)]
                       (if (== idx -1)
                         (do
                           (if fast-bos
                             (do (buf/fastWriteByte fast-bos codes/PUT_PRIORITY_CACHE)
                                 (when-not (buf/fastWriteString fast-bos nm-s)
                                   (defaultWriteString this nm-s)))
                             (do (rawOut/write-byte! raw-out codes/PUT_PRIORITY_CACHE)
                                 (defaultWriteString this nm-s)))
                           -1)
                         (if (< idx ranges/PRIORITY_CACHE_PACKED_END)
                           (let [code (+ codes/PRIORITY_CACHE_PACKED_START idx)]
                             (if fast-bos
                               (buf/fastWriteByte fast-bos code)
                               (rawOut/write-byte! raw-out code))
                             code)
                           (do
                             (if fast-bos
                               (buf/fastWriteByte fast-bos codes/GET_PRIORITY_CACHE)
                               (rawOut/write-byte! raw-out codes/GET_PRIORITY_CACHE))
                             (internalWriteInt this idx)
                             -1)))))]
            (when (and (>= c2 0) (>= c1 0))
              (let [^KwWriteCache target (or kc
                                             (let [nkc (KwWriteCache. (object-array 64) (int-array 128))]
                                               (set! kwCache nkc)
                                               nkc))
                    slot (bit-and (hash kw) 63)
                    off (* slot 2)]
                (aset ^objects (.-kws target) slot kw)
                (aset ^ints (.-codes target) off c1)
                (aset ^ints (.-codes target) (inc off) c2))))))))

  IFressianWriter
  (writeCode [this code] (write-byte! this code))

  (writeCount [this n] (internalWriteInt this n))

  (writeNull [this] (write-byte! this codes/NULL))

  (writeBoolean [this b]
    (if (nil? b)
      (write-byte! this codes/NULL)
      (write-byte! this (if b codes/TRUE codes/FALSE)))
    this)

  (writeInt [this i]
    (if (nil? i)
      (write-byte! this codes/NULL)
      (internalWriteInt this i))
    this)

  (writeFloat [this f]
    (write-byte! this codes/FLOAT)
    (rawOut/write-float! raw-out f)
    this)

  (writeDouble [this d]
    (write-double! this d)
    this)

  (writeBytes [this bytes]
    (if (nil? bytes)
      (write-byte! this codes/NULL)
      (writeBytes this bytes 0 (alength bytes)))
    this)

  (writeBytes [this bytes offset length]
    (if (< length ranges/BYTES_PACKED_LENGTH_END)
      (do
        (write-byte! this (+ codes/BYTES_PACKED_LENGTH_START length))
        (write-bytes! this bytes offset length))
      (loop [len length
             off offset]
        (if (< ranges/BYTE_CHUNK_SIZE len)
          (do
            (write-byte! this codes/BYTES_CHUNK)
            (internalWriteInt this ranges/BYTE_CHUNK_SIZE)
            (write-bytes! this bytes off ranges/BYTE_CHUNK_SIZE)
            (recur (- len ranges/BYTE_CHUNK_SIZE) (+ off ranges/BYTE_CHUNK_SIZE)))
          (do
            (write-byte! this codes/BYTES)
            (internalWriteInt this len)
            (write-bytes! this bytes off len)))))
    this)

  (writeString [this s] (defaultWriteString this s))

  (writeObject [this o] (write-object! this o))
  (writeObject [this o cache?] (write-object-cached! this o cache?))

  (writeAs [this tag o] (write-via-lookup! this tag o false))
  (writeAs [this tag o cache?] (write-via-lookup! this tag o cache?))

  (getPriorityCache [this] (priority-cache! this))

  (getStructCache [this] (struct-cache! this))

  (clearCaches [_this]
    (when (and priorityCache (not (hop/isEmpty priorityCache)))
      (hop/_clear priorityCache))
    (when (and structCache (not (hop/isEmpty structCache)))
      (hop/_clear structCache))
    (set! lastNs nil)
    (set! lastNsCode -1)
    (set! kwCache nil))

  (resetCaches [this]
    (write-byte! this codes/RESET_CACHES)
    (clearCaches this)
    this)

  (shouldSkipCache- [_this o] (should-skip-cache? o))

  (doWrite- [this tag o handler cache?] (do-write! this tag o handler cache?))

  (writeList [this lst] (write-list! this lst))

  (beginOpenList [this]
    (if-not (zero? (rawOut/bytes-written raw-out))
      (throw (ex-info "openList must be called from the top level, outside any footer context." {}))
      (write-byte! this codes/BEGIN_OPEN_LIST))
    this)

  (beginClosedList [this]
    (write-byte! this codes/BEGIN_CLOSED_LIST)
    this)

  (endList [this]
    (write-byte! this codes/END_COLLECTION)
    this)

  (writeTag [this tag component-count]
    (write-tag! this tag component-count))

  (writeFooter [this]
    (internalWriteFooter this (rawOut/bytes-written raw-out))
    (clearCaches this)
    this))

(defn- write-byte! [^FressianWriter wtr b]
  (if-let [bos (.-fast-bos wtr)]
    (buf/fastWriteByte bos b)
    (rawOut/write-byte! (.-raw-out wtr) b)))

(defn- write-bytes! [^FressianWriter wtr ^bytes bs off len]
  (if-let [bos (.-fast-bos wtr)]
    (buf/fastWriteBytes bos bs off len)
    (rawOut/write-bytes! (.-raw-out wtr) bs off len)))

(defn- write-int48! [^FressianWriter wtr i]
  (if-let [bos (.-fast-bos wtr)]
    (buf/fastWriteI48 bos i)
    (rawOut/write-int48! (.-raw-out wtr) i)))

(defn- write-int64! [^FressianWriter wtr i]
  (if-let [bos (.-fast-bos wtr)]
    (buf/fastWriteI64 bos i)
    (rawOut/write-int64! (.-raw-out wtr) i)))

(defn- write-double! [^FressianWriter wtr d]
  (if-let [bos (.-fast-bos wtr)]
    (buf/fastWriteDouble bos d)
    (cond
      (== d 0.0) (rawOut/write-byte! (.-raw-out wtr) codes/DOUBLE_0)
      (== d 1.0) (rawOut/write-byte! (.-raw-out wtr) codes/DOUBLE_1)
      :else (let [raw (.-raw-out wtr)]
              (rawOut/write-byte! raw codes/DOUBLE)
              (rawOut/write-int64! raw (Double/doubleToRawLongBits (double d)))))))

(defn- priority-cache! [^FressianWriter wtr]
  (or (.-priorityCache wtr)
      (let [c (hop/hopmap 32)]
        (set! (.-priorityCache wtr) c)
        c)))

(defn- struct-cache! [^FressianWriter wtr]
  (or (.-structCache wtr)
      (let [c (hop/hopmap 4)]
        (set! (.-structCache wtr) c)
        c)))

(defn write-tag!
  "Direct non-protocol writeTag for FressianWriter."
  [^FressianWriter wtr tag component-count]
  (if-let [shortcut-code (get codes/tag->code tag)]
    (write-byte! wtr shortcut-code)
    (let [index (hop/old-index! (struct-cache! wtr) tag)]
      (cond
        (== index -1)
        (do
          (write-byte! wtr codes/STRUCTTYPE)
          ;; cannot control how keys are written on JVM so leaving as default
          (defaultWriteString wtr tag)
          (internalWriteInt wtr component-count))

        (< index ranges/STRUCT_CACHE_PACKED_END)
        (write-byte! wtr (+ codes/STRUCT_CACHE_PACKED_START index))

        :else
        (do
          (write-byte! wtr codes/STRUCT) ;<= when cache length exceeds packing
          (internalWriteInt wtr index)))))
  wtr)

(defn internalWriteInt [wtr n]
  (cond
    (and (>= n -1) (<= n 63))
    (write-byte! wtr n)

    (and (>= n -4095) (<= n 4095))
    (let [lo (bit-and n 0xFF)
          tag (+ codes/INT_PACKED_2_ZERO (quot (- n lo) 256))]
      (if-let [bos (.-fast-bos wtr)]
        (buf/fastWrite2 bos tag lo)
        (let [raw (.-raw-out wtr)]
          (rawOut/write-byte! raw tag)
          (rawOut/write-byte! raw lo))))

    (and (>= n -524287) (<= n 524287))
    (let [lo (bit-and n 0xFFFF)
          tag (+ codes/INT_PACKED_3_ZERO (quot (- n lo) 65536))]
      (if-let [bos (.-fast-bos wtr)]
        (buf/fastWriteTagI16 bos tag lo)
        (let [raw (.-raw-out wtr)]
          (rawOut/write-byte! raw tag)
          (rawOut/write-int16! raw lo))))

    (and (>= n -33554431) (<= n 33554431))
    (let [lo (bit-and n 0xFFFFFF)
          tag (+ codes/INT_PACKED_4_ZERO (quot (- n lo) 16777216))]
      (if-let [bos (.-fast-bos wtr)]
        (buf/fastWriteTagI24 bos tag lo)
        (let [raw (.-raw-out wtr)]
          (rawOut/write-byte! raw tag)
          (rawOut/write-int24! raw lo))))

    (and (>= n -8589934591) (<= n 8589934591))
    (let [lo (bit-and n 0xFFFFFFFF)
          tag (+ codes/INT_PACKED_5_ZERO (quot (- n lo) 4294967296))]
      (if-let [bos (.-fast-bos wtr)]
        (buf/fastWriteTagI32 bos tag lo)
        (let [raw (.-raw-out wtr)]
          (rawOut/write-byte! raw tag)
          (rawOut/write-int32! raw lo))))

    (and (>= n -2199023255551) (<= n 2199023255551))
    (let [lo (bit-and n 0xFFFFFFFFFF)
          tag (+ codes/INT_PACKED_6_ZERO (quot (- n lo) 1099511627776))]
      (if-let [bos (.-fast-bos wtr)]
        (buf/fastWriteTagI40 bos tag lo)
        (let [raw (.-raw-out wtr)]
          (rawOut/write-byte! raw tag)
          (rawOut/write-int40! raw lo))))

    (and (>= n -562949953421311) (<= n 562949953421311))
    (let [lo (bit-and n 0xFFFFFFFFFFFF)
          tag (+ codes/INT_PACKED_7_ZERO (quot (- n lo) 281474976710656))]
      (if-let [bos (.-fast-bos wtr)]
        (buf/fastWriteTagI48 bos tag lo)
        (do
          (write-byte! wtr tag)
          (write-int48! wtr lo))))

    :else
    (if-let [bos (.-fast-bos wtr)]
      (buf/fastWriteTagI64 bos codes/INT n)
      (do
        (write-byte! wtr codes/INT)
        (write-int64! wtr n)))))

(defn internalWriteFooter [wrt length]
  (let [raw-out (.-raw-out wrt)]
    (rawOut/write-int32! raw-out codes/FOOTER_MAGIC)
    (rawOut/write-int32! raw-out length)
    (rawOut/write-int32! raw-out (rawOut/get-checksum raw-out))))

(defn defaultWriteString
  "Encode the whole string to UTF-8 up front (jolt's byte-array already does
  this — no chunked-encode-into-a-scratch-buffer needed the way upstream's
  JS side needs), then frame it in <=65535-byte pieces exactly like
  writeBytes does for raw bytes — a final piece under 8 bytes packs into the
  tag byte; a final piece at or over that uses STRING+count; any non-final
  piece uses STRING_CHUNK+count."
  [this s]
  (let [st (if (string? s) s (str s))
        bos (.-fast-bos this)]
    (when-not (and bos (buf/fastWriteString bos st))
      (let [bytes (byte-array st)
            total (alength bytes)]
        (if (<= total ranges/BYTE_CHUNK_SIZE)
          (do
            (if (< total ranges/STRING_PACKED_LENGTH_END)
              (write-byte! this (+ codes/STRING_PACKED_LENGTH_START total))
              (do (write-byte! this codes/STRING) (internalWriteInt this total)))
            (write-bytes! this bytes 0 total))
          (loop [off 0]
            (let [remaining (- total off)
                  chunk-len (min remaining ranges/BYTE_CHUNK_SIZE)
                  final? (== (+ off chunk-len) total)]
              (cond
                (and final? (< chunk-len ranges/STRING_PACKED_LENGTH_END))
                (write-byte! this (+ codes/STRING_PACKED_LENGTH_START chunk-len))

                final?
                (do (write-byte! this codes/STRING) (internalWriteInt this chunk-len))

                :else
                (do (write-byte! this codes/STRING_CHUNK) (internalWriteInt this chunk-len)))
              (write-bytes! this bytes off chunk-len)
              (when-not final?
                (recur (+ off chunk-len))))))))))

(defn- should-skip-cache? [o]
  (or (nil? o)
      (boolean? o)
      (and (string? o) (zero? (count o)))
      (and (number? o) (or (== 0.0 o) (== 1.0 o)))))

(defn- do-write! [wtr _tag o handler cache?]
  (if (or (not cache?) (should-skip-cache? o))
    (handler wtr o)
    (let [index (hop/old-index! (priority-cache! wtr) o)]
      (if (== index -1)
        (do
          (write-byte! wtr codes/PUT_PRIORITY_CACHE)
          (handler wtr o))
        (if (< index ranges/PRIORITY_CACHE_PACKED_END)
          (write-byte! wtr (+ codes/PRIORITY_CACHE_PACKED_START index))
          (do
            (write-byte! wtr codes/GET_PRIORITY_CACHE)
            (internalWriteInt wtr index)))))))

(defn- write-via-lookup! [wtr tag o cache?]
  (if-let [handler ((.-lookup wtr) tag o)]
    (do-write! wtr tag o handler cache?)
    (throw (ex-info (str "no handler for tag :" (pr-str tag) ", type: " (pr-str (type o))) {}))))

(defn- write-cached-string! [wtr s]
  (cond
    (nil? s) (write-byte! wtr codes/NULL)
    (zero? (count s)) (defaultWriteString wtr s)
    :else
    (let [index (hop/old-index! (priority-cache! wtr) s)]
      (if (== index -1)
        (do
          (write-byte! wtr codes/PUT_PRIORITY_CACHE)
          (defaultWriteString wtr s))
        (if (< index ranges/PRIORITY_CACHE_PACKED_END)
          (write-byte! wtr (+ codes/PRIORITY_CACHE_PACKED_START index))
          (do
            (write-byte! wtr codes/GET_PRIORITY_CACHE)
            (internalWriteInt wtr index)))))))

(def ^:private array-map-class (class {}))
(def ^:private hash-map-class (class (into {} (for [i (range 16)] [i i]))))
(def ^:private vector-class (class []))
(def ^:private hash-set-class (class #{}))
(def ^:private bigint-class (class 18446744073709551615))

(defn write-object!
  "Direct non-protocol writeObject for FressianWriter."
  [^FressianWriter wtr o]
  (if (.-fast-defaults? wtr)
    (cond
      (keyword? o) (writeKeyword- wtr o)
      (string? o) (defaultWriteString wtr o)
      (int? o) (internalWriteInt wtr o)
      (double? o) (write-double! wtr o)
      (nil? o) (write-byte! wtr codes/NULL)
      (boolean? o) (write-byte! wtr (if o codes/TRUE codes/FALSE))
      (map? o) (if (record? o)
                 (write-via-lookup! wtr nil o false)
                 (writeMap wtr o))
      (vector? o) (write-list! wtr o)
      (uuid? o) (writeUUID wtr o)
      (set? o) (writeSet wtr o)
      (symbol? o) (write-named-code! wtr codes/SYM o)
      (identical? (class o) java.util.Date) (writeInst wtr o)
      (float? o) (write-double! wtr o)
      (integer? o) (write-bigint wtr o)
      :else (write-via-lookup! wtr nil o false))
    (if (.-fast-concrete? wtr)
      (cond
        (keyword? o) (writeKeyword- wtr o)
        (string? o) (defaultWriteString wtr o)
        (int? o) (internalWriteInt wtr o)
        (double? o) (write-double! wtr o)
        (nil? o) (write-byte! wtr codes/NULL)
        (boolean? o) (write-byte! wtr (if o codes/TRUE codes/FALSE))
        (uuid? o) (writeUUID wtr o)
        (symbol? o) (write-named-code! wtr codes/SYM o)
        :else
        (let [c (class o)]
          (cond
            (or (identical? c array-map-class) (identical? c hash-map-class)) (writeMap wtr o)
            (identical? c vector-class) (write-list! wtr o)
            (identical? c hash-set-class) (writeSet wtr o)
            (identical? c java.util.Date) (writeInst wtr o)
            (identical? c bigint-class) (write-bigint wtr o)
            :else (write-via-lookup! wtr nil o false))))
      (write-via-lookup! wtr nil o false)))
  wtr)

(defn write-object-cached!
  [^FressianWriter wtr o cache?]
  (if (not cache?)
    (write-object! wtr o)
    (if (and (or (.-fast-defaults? wtr) (.-fast-concrete? wtr)) (string? o))
      (do (write-cached-string! wtr o) wtr)
      (do (write-via-lookup! wtr nil o true) wtr))))

(defn write-list! [^FressianWriter wtr lst]
  (if (nil? lst)
    (write-byte! wtr codes/NULL)
    (let [length (count lst)]
      (if (< length ranges/LIST_PACKED_LENGTH_END)
        (write-byte! wtr (+ length codes/LIST_PACKED_LENGTH_START))
        (do
          (write-byte! wtr codes/LIST)
          (internalWriteInt wtr length)))
      (if (vector? lst)
        (loop [i 0]
          (when (< i length)
            (write-object! wtr (nth lst i))
            (recur (inc i))))
        (doseq [item lst]
          (write-object! wtr item)))))
  wtr)

(defn writeNumber [this n]
  (if (integer? n) (internalWriteInt this n) (write-double! this n))
  this)

(defn fullname [kw]
  (if-not (qualified-keyword? kw)
    (name kw)
    (str (namespace kw) "/" (name kw))))

(defn- write-map-entry! [wrt k v]
  (write-object! wrt k)
  (write-object! wrt v)
  wrt)

(defn- write-map-entry-stringify! [wrt k v]
  (write-object! wrt (if (keyword? k) (fullname k) k))
  (write-object! wrt v)
  wrt)

(defn- write-set-item! [wtr item]
  (write-object! wtr item)
  wtr)

(defn writeMap [wrt m]
  (write-byte! wrt codes/MAP)
  (let [len (* 2 (count m))]
    (if (< len ranges/LIST_PACKED_LENGTH_END)
      (write-byte! wrt (+ len codes/LIST_PACKED_LENGTH_START))
      (do
        (write-byte! wrt codes/LIST)
        (internalWriteInt wrt len)))
    (if-not *stringify-keys*
      (reduce-kv write-map-entry! wrt m)
      (reduce-kv write-map-entry-stringify! wrt m))))

(defn- write-named-code! [wtr code s]
  (write-byte! wtr code)
  (if (or (.-fast-defaults? wtr) (.-fast-concrete? wtr))
    (do
      (write-cached-string! wtr (namespace s))
      (write-cached-string! wtr (name s)))
    (do
      (write-via-lookup! wtr nil (namespace s) true)
      (write-via-lookup! wtr nil (name s) true))))

(defn- writeNamed [tag wtr s]
  (writeTag wtr tag 2)
  (if (or (.-fast-defaults? wtr) (.-fast-concrete? wtr))
    (do
      (write-cached-string! wtr (namespace s))
      (write-cached-string! wtr (name s)))
    (do
      (write-via-lookup! wtr nil (namespace s) true)
      (write-via-lookup! wtr nil (name s) true))))

(defn writeSet [wtr s]
  (write-byte! wtr codes/SET)
  (let [len (count s)]
    (if (< len ranges/LIST_PACKED_LENGTH_END)
      (write-byte! wtr (+ len codes/LIST_PACKED_LENGTH_START))
      (do
        (write-byte! wtr codes/LIST)
        (internalWriteInt wtr len)))
    (reduce write-set-item! wtr s)))

(defn writeInst [wtr ^java.util.Date date]
  (write-byte! wtr codes/INST)
  (internalWriteInt wtr (.getTime date)))

(defn writeUri [wtr ^java.net.URI u]
  (write-byte! wtr codes/URI)
  (defaultWriteString wtr (.toString u)))

(defn writeRegex [wtr ^java.util.regex.Pattern re]
  (write-byte! wtr codes/REGEX)
  (defaultWriteString wtr (.pattern re)))

(defn writeUUID [wtr ^java.util.UUID u]
  (if-let [bos (.-fast-bos wtr)]
    (buf/fastWriteUuid bos (.getMostSignificantBits u) (.getLeastSignificantBits u))
    (let [raw (.-raw-out wtr)]
      (rawOut/write-byte! raw codes/_UUID)
      (rawOut/write-byte! raw codes/BYTES)
      (rawOut/write-byte! raw 16)
      (rawOut/write-int64! raw (.getMostSignificantBits u))
      (rawOut/write-int64! raw (.getLeastSignificantBits u)))))

(defn writeByteArray [wrt bytes]
  (writeBytes wrt bytes))

(defn writeIntArray [^FressianWriter wtr ^ints a]
  (write-byte! wtr codes/INT_ARRAY)
  (let [length (alength a)]
    (internalWriteInt wtr length)
    (loop [i 0]
      (when (< i length)
        (internalWriteInt wtr (aget a i))
        (recur (inc i))))))

(defn writeFloatArray [^FressianWriter wtr ^floats a]
  (write-byte! wtr codes/FLOAT_ARRAY)
  (let [length (alength a)]
    (internalWriteInt wtr length)
    (let [raw (.-raw-out wtr)]
      (loop [i 0]
        (when (< i length)
          (write-byte! wtr codes/FLOAT)
          (rawOut/write-float! raw (aget a i))
          (recur (inc i)))))))

(defn writeDoubleArray [^FressianWriter wtr ^doubles a]
  (write-byte! wtr codes/DOUBLE_ARRAY)
  (let [length (alength a)]
    (internalWriteInt wtr length)
    (if-let [bos (.-fast-bos wtr)]
      (buf/fastWriteDoubleArray bos a)
      (loop [i 0]
        (when (< i length)
          (write-double! wtr (aget a i))
          (recur (inc i)))))))

(defn writeBooleanArray [^FressianWriter wtr ^booleans a]
  (write-byte! wtr codes/BOOLEAN_ARRAY)
  (let [length (alength a)]
    (internalWriteInt wtr length)
    (loop [i 0]
      (when (< i length)
        (write-byte! wtr (if (aget a i) codes/TRUE codes/FALSE))
        (recur (inc i))))))

(defn writeLongArray [^FressianWriter wtr ^longs a]
  (write-byte! wtr codes/LONG_ARRAY)
  (let [length (alength a)]
    (internalWriteInt wtr length)
    (loop [i 0]
      (when (< i length)
        (internalWriteInt wtr (aget a i))
        (recur (inc i))))))

(defn writeObjectArray [^FressianWriter wtr ^objects a]
  (write-byte! wtr codes/OBJECT_ARRAY)
  (let [length (alength a)]
    (internalWriteInt wtr length)
    (loop [i 0]
      (when (< i length)
        (write-object! wtr (aget a i))
        (recur (inc i))))))

(defn class-sym
  "Record types need a string so the name can survive munging. Is converted to
   symbol before serializing.

   CALLER NOTE: build the `rec->tag`/`record->name` map's keys from an actual
   INSTANCE's class — `{(class (->Foo ...)) \"foo\"}` — not the bare record
   type name — `{Foo \"foo\"}`. Confirmed under jolt (unlike real Clojure): a
   defrecord type referenced by its bare name, even from within its own
   namespace, does not `=` the Class obtained from an actual instance of it —
   the same gap documented for the array-dispatch keys earlier in this
   namespace, just not limited to array or cross-namespace types after all."
  [rec rec->tag]
  (let [name (get rec->tag (type rec))]
    (if (string? name)
      (symbol name)
      (throw (ex-info "writing records requires corresponding entry in record->name" {:type (type rec)})))))

(defn writeRecord [w rec rec->tag]
  (writeTag w "record" 2)
  (writeObject w (class-sym rec rec->tag) true)
  (writeTag w "map" 1)
  (beginClosedList w)
  (doseq [[field value] rec]
    (writeObject w field true)
    (writeObject w value))
  (endList w))

(defn write-bigint
  [wrt n]
  (writeTag wrt "bigint" 1)
  (writeBytes wrt (bn/bigint->bytes n)))

(defn write-bigdecimal
  "BIGDEC = unscaled (bigint, as bytes) + integer scale. Mirrors JVM Fressian's
   default BigDecimal write; JVM-readable back to a java.math.BigDecimal."
  [wrt x]
  (writeTag wrt "bigdec" 2)
  (writeBytes wrt (bn/bigint->bytes (bd/->unscaled x)))
  (writeInt wrt (bd/->scale x)))

(defn writeChar
  [wrt ^Character ch]
  (writeTag wrt "char" 1)
  (writeInt wrt (int ch)))

(def default-write-handlers
  (table/from-array
    [Long writeNumber
     clojure.lang.BigInt write-bigint
     Double writeNumber
     String writeString
     Boolean writeBoolean
     Character writeChar
     java.util.Date writeInst
     java.util.regex.Pattern writeRegex
     "[B" writeByteArray
     "[I" writeIntArray
     "[F" writeFloatArray
     "[D" writeDoubleArray
     "[J" writeLongArray
     "[Z" writeBooleanArray
     "[Ljava.lang.Object;" writeObjectArray
     ;; (class (bd/bigdec 0 0)), not the bare bd/Bigdec symbol: referencing a
     ;; defrecord type by its bare name doesn't resolve to a real
     ;; java.lang.Class under jolt the way Long/String/etc. do (confirmed:
     ;; `(= (class (bd/bigdec 0 0)) bd/Bigdec)` is false — and this isn't
     ;; specific to a cross-namespace reference either; see class-sym's
     ;; docstring below) — only the Class obtained from an actual instance
     ;; behaves like the ones already used successfully elsewhere in this
     ;; table.
     (class (bd/bigdec 0 0)) write-bigdecimal
     java.net.URI writeUri
     ;; writeNull is 1-arg (writeNull is also called directly, unlike every
     ;; other handler here); the handler table always invokes as (handler
     ;; this o), so it needs a 2-arg adapter. Upstream's cljs handler table
     ;; gets away with wiring writeNull in directly because JS silently
     ;; drops a function call's extra argument; jolt, like the JVM, enforces
     ;; arity strictly.
     nil (fn [wtr _o] (writeNull wtr))
     java.util.UUID writeUUID
     clojure.lang.Keyword #(writeNamed "key" %1 %2)
     clojure.lang.Symbol #(writeNamed "sym" %1 %2)
     clojure.lang.IPersistentMap writeMap
     clojure.lang.IPersistentSet writeSet
     clojure.lang.IPersistentVector writeList
     clojure.lang.ISeq writeList
     clojure.lang.MapEntry writeList
     "boolean[]" writeBooleanArray
     "long[]" writeLongArray
     "Object[]" writeObjectArray
     "char" writeChar]))

(defn- build-inh-pairs [handlers]
  (into []
        (keep (fn [[k v]] (when (class? k) [k v])))
        (partition 2 (table/entries handlers))))

(defn build-inheritance-lookup [handlers]
  (let [pairs (build-inh-pairs handlers)
        n (count pairs)]
    (fn [o]
      (loop [i 0]
        (when (< i n)
          (let [pair (nth pairs i)
                c (nth pair 0)]
            (if (instance? c o)
              (nth pair 1)
              (recur (inc i)))))))))

(def ^:private default-concrete-handlers
  (hash-map
    array-map-class writeMap
    hash-map-class writeMap
    vector-class writeList
    hash-set-class writeSet
    (class (list 1)) writeList
    (class ()) writeList))

(def ^:private no-handler (Object.))
(def ^:private max-resolved-cache-size 512)
(def ^:private max-handler-cache-entries 32)

(defn- make-lookup-fn
  [base-map resolved-atom inh-lookup custom-record-writer rec->tag]
  (let [record-fn (if custom-record-writer
                    (fn [wrt rec] (custom-record-writer wrt rec rec->tag))
                    (fn [wrt rec] (writeRecord wrt rec rec->tag)))]
    (fn [tag obj]
      (if (some? tag)
        (get base-map tag)
        (let [c (class obj)
              resolved @resolved-atom
              h (get resolved c)]
          (if (some? h)
            (when-not (identical? h no-handler) h)
            (let [k (if (and c (.isArray ^Class c)) (.getName ^Class c) c)
                  h (if (identical? k c) nil (get resolved k))]
              (if (some? h)
                (when-not (identical? h no-handler) h)
                (if (record? obj)
                  record-fn
                  (let [found (inh-lookup obj)]
                    (when (< (count @resolved-atom) max-resolved-cache-size)
                      (swap! resolved-atom assoc k (if (some? found) found no-handler)))
                    found))))))))))

(def ^:private fast-path-samples
  [:a "a" 1 18446744073709551615 1.5 (float 1.5) true
   {} (into {} (for [i (range 16)] [i i])) [] #{}
   (java.util.UUID. 0 0) (java.util.Date. 0) 'a])

(defn- flatten-handler-keys [normalized-handlers]
  (mapcat (fn [k] (if (coll? k) k [k])) (keys normalized-handlers)))

(defn- has-non-string-key? [normalized-handlers]
  (boolean (some (complement string?) (flatten-handler-keys normalized-handlers))))

(defn- overrides-fast-defaults? [normalized-handlers]
  (boolean
    (some (fn [k]
            (cond
              (nil? k) true
              (string? k) false
              (class? k) (some #(instance? k %) fast-path-samples)
              :else true))
          (flatten-handler-keys normalized-handlers))))

(defn- make-write-bundle
  [normalized-handlers seed-concrete?]
  (let [handlers (if (empty? normalized-handlers)
                   default-write-handlers
                   (table/add-handlers (table/from-table default-write-handlers) normalized-handlers))
        base-map (table/as-map handlers)
        fast-defaults? (or (empty? normalized-handlers)
                           (not (has-non-string-key? normalized-handlers)))
        fast-concrete? (and (not fast-defaults?)
                            (not (overrides-fast-defaults? normalized-handlers)))
        initial-resolved (if seed-concrete?
                           (merge base-map default-concrete-handlers)
                           base-map)
        resolved-atom (atom initial-resolved)
        inh-lookup (build-inheritance-lookup handlers)
        custom-record-writer (get base-map "record")
        default-lookup (make-lookup-fn base-map resolved-atom inh-lookup custom-record-writer nil)]
    {:base-map base-map
     :resolved-atom resolved-atom
     :inh-lookup inh-lookup
     :custom-record-writer custom-record-writer
     :default-lookup default-lookup
     :fast-defaults? fast-defaults?
     :fast-concrete? fast-concrete?}))

(def ^:private default-write-bundle
  (make-write-bundle nil true))

(def ^:private write-bundle-cache
  (atom {:last-k nil :last-v nil :entries []}))

(defn- lookup-bundle-entry [entries k]
  (loop [i 0 n (count entries)]
    (when (< i n)
      (let [e (nth entries i)]
        (if (identical? (nth e 0) k)
          (nth e 1)
          (recur (inc i) n))))))

(defn- cache-bundle! [cache-atom k v]
  (swap! cache-atom
         (fn [{:keys [entries]}]
           (let [entries (if (>= (count entries) max-handler-cache-entries)
                           (subvec entries 1)
                           entries)]
             {:last-k k
              :last-v v
              :entries (conj entries [k v])})))
  v)

(declare normalize-handlers valid-user-handlers?)

(defn- get-write-bundle [raw-handlers]
  (if (nil? raw-handlers)
    default-write-bundle
    (let [c @write-bundle-cache]
      (if (identical? raw-handlers (:last-k c))
        (:last-v c)
        (if (empty? raw-handlers)
          (do
            (assert (valid-user-handlers? raw-handlers) "invalid write handler shape")
            default-write-bundle)
          (or (lookup-bundle-entry (:entries c) raw-handlers)
              (let [normalized (normalize-handlers raw-handlers)]
                (assert (valid-user-handlers? normalized) "invalid write handler shape")
                (cache-bundle! write-bundle-cache raw-handlers (make-write-bundle normalized false)))))))))

(defn build-handler-lookup
  [user-handlers rec->tag]
  (let [bundle (if (empty? user-handlers)
                 default-write-bundle
                 (make-write-bundle user-handlers false))]
    (if (nil? rec->tag)
      (:default-lookup bundle)
      (make-lookup-fn (:base-map bundle)
                      (:resolved-atom bundle)
                      (:inh-lookup bundle)
                      (:custom-record-writer bundle)
                      rec->tag))))

(defn valid-handler-key?
  "singular or coll of constructors and string tags"
  [k]
  (if (coll? k)
    (every? #(or (class? %) (string? %)) k)
    (or (class? k) (string? k))))

(defn valid-user-handlers?
  [uh]
  (and (map? uh)
       (every? fn? (vals uh))
       (every? valid-handler-key? (keys uh))))

(defn valid-record->name?
  "each key should be a record class"
  [m]
  (and (map? m)
       (every? class? (keys m))
       (every? string? (vals m))))

(defn normalize-handlers
  "Normalize type->tag->writer (a la data.fressian) to flat type->writer"
  [user-handlers]
  (reduce-kv (fn [acc type tag-writer-map]
               (if (map? tag-writer-map)
                 (assoc acc type (val (first tag-writer-map)))
                 (assoc acc type tag-writer-map)))
             {}
             user-handlers))

(defn writer*
  "Direct non-varargs writer constructor used by fress.api/write and writer."
  [out handlers record->name checksum? offset]
  (let [bundle (get-write-bundle handlers)
        _ (when record->name (assert (valid-record->name? record->name)))
        lookup-fn (if (nil? record->name)
                    (:default-lookup bundle)
                    (make-lookup-fn (:base-map bundle)
                                    (:resolved-atom bundle)
                                    (:inh-lookup bundle)
                                    (:custom-record-writer bundle)
                                    record->name))
        fast-defs? (boolean (:fast-defaults? bundle))
        fast-conc? (boolean (:fast-concrete? bundle))]
    (if (and (not checksum?) (instance? fress.impl.buffer.BytesOutputStream out))
      (FressianWriter. (rawOut/->RawOutput out nil true) out fast-defs? fast-conc? nil nil nil -1 nil lookup-fn)
      (let [raw-out (rawOut/raw-output* out (or offset 0) checksum?)
            fast-bos (when (and (not checksum?)
                                (instance? fress.impl.raw_output.RawOutput raw-out)
                                (.-bos? ^fress.impl.raw_output.RawOutput raw-out))
                       (.-out ^fress.impl.raw_output.RawOutput raw-out))]
        (FressianWriter. raw-out fast-bos fast-defs? fast-conc? nil nil nil -1 nil lookup-fn)))))

(defn writer
  "Create a writer that combines userHandlers with the normal type handlers
   built into Fressian."
  [out & {:keys [handlers record->name checksum? offset]}]
  (writer* out handlers record->name (if (some? checksum?) checksum? true) offset))
