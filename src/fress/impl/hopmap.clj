(ns fress.impl.hopmap
  "Ported from upstream's fress.impl.hopmap — an open-addressing hash table
  (a 'hopscotch'-style scheme: each bucket has a PRIMARY slot pair used only
  when a hash lands there directly, and a SECONDARY/collision slot pair used
  when a different bucket's probe sequence passes through during linear
  probing) used for the reader/writer's priority cache.

  Ported mechanically: `<<` -> bit-shift-left, upstream's atom-based bkt
  mutation inside a loop -> a loop-rebound local (no behavioral difference,
  just avoids an unneeded atom on a purely single-threaded, sequential
  counter), upstream's deftype fields (implicitly mutable in cljs) -> jolt
  deftype fields with explicit ^:unsynchronized-mutable, upstream's
  in-place `keys` array grow-via-.-length assignment (a plain JS array
  feature with no jolt equivalent) -> allocate a new, bigger object-array and
  copy the old contents in.

  _findSlot's collision-probe loop is NOT carried over as upstream wrote it.
  Upstream's loop terminates only when `bkt` wraps back around to 0 — it
  computes the probed slot's hash into `idx` but never actually checks it,
  unlike `_get`/`_intern`'s own probe loops, which do. Reproduced faithfully
  at first, this loses entries for real: inserting 10 keys into a hopmap
  that starts small enough to resize partway through already drops two of
  them (confirmed empirically — keys inserted immediately before a resize
  they themselves trigger come back not-found afterward), because
  mid-resize re-insertion can walk onto an already-occupied bucket and
  _findSlot hands out that slot anyway instead of continuing to probe,
  silently overwriting the entry already there. _findSlot here instead
  probes exactly like _get/_intern do — advance bkt until the probed
  bucket's own hash is actually zero — which is what 'find an empty slot'
  has to mean for this to work at all.")

(defprotocol IHopMap
  (clear [this])
  (oldIndex [this k])
  (isEmpty [this])
  (intern [this k])
  (resize [this])
  (findSlot [this hash]))

(declare _get _clear _oldIndex _intern _resize _findSlot)

(deftype InterleavedIndexHopMap
  [^:unsynchronized-mutable ^long cap
   ^:unsynchronized-mutable hopidx
   ^:unsynchronized-mutable keys
   ^:unsynchronized-mutable ^long count]
  clojure.lang.ILookup
  (valAt [this k] (_get this k))
  (valAt [this k not-found] (let [v (_get this k)] (if (== v -1) not-found v)))
  IHopMap
  (isEmpty [_this] (zero? count))
  (clear [this] (_clear this))
  (oldIndex [this k] (_oldIndex this k))
  (intern [this k] (_intern this k))
  (resize [this] (_resize this))
  (findSlot [this h] (_findSlot this h)))

(defn _hash ^long [k]
  (let [h (hash k)]
    (if (zero? h) ; reserve 0 for no-entry
      42
      h)))

(defn _get
  "@param k, non-null
   @return the integer associated with k, or -1 if not present"
  [^InterleavedIndexHopMap this k]
  (let [^ints hopidx (.-hopidx this)
        ^objects keys (.-keys this)
        h (_hash k)
        mask (dec (.-cap this))
        bkt0 (bit-and h mask)
        slot0 (* bkt0 4)
        bhash0 (aget hopidx slot0)]
    (if (zero? bhash0)
      -1
      (let [key-index0 (aget hopidx (inc slot0))
            bkey0 (aget keys key-index0)]
        (if (and (== h bhash0) (or (identical? k bkey0) (= k bkey0)))
          key-index0
          (loop [bkt (bit-and (inc bkt0) mask)]
            (let [slot (+ (* bkt 4) 2)
                  bhash (aget hopidx slot)]
              (if (zero? bhash)
                -1
                (let [key-index (aget hopidx (inc slot))
                      bkey (aget keys key-index)]
                  (if (and (== h bhash) (or (identical? bkey k) (= bkey k)))
                    key-index
                    (recur (bit-and (inc bkt) mask))))))))))))

(defn _clear [^InterleavedIndexHopMap this]
  (set! (.-count this) 0)
  (let [^objects keys (.-keys this)
        ^ints hopidx (.-hopidx this)
        cap (.-cap this)
        cap2 (* cap 4)]
    (loop [i 0]
      (when (< i cap)
        (aset keys i nil)
        (recur (inc i))))
    (loop [i 0]
      (when (< i cap2)
        (aset hopidx i 0)
        (recur (inc i))))))

(defn- intern-at! [^InterleavedIndexHopMap this slot h k]
  (let [i (.-count this)
        ^ints hopidx (.-hopidx this)
        ^objects keys (.-keys this)
        next-count (inc i)]
    (aset hopidx slot h)
    (aset hopidx (inc slot) i)
    (aset keys i k)
    (set! (.-count this) next-count)
    (when (== next-count (.-cap this))
      (_resize this))
    i))

(defn old-index!
  "Direct non-protocol entry point for InterleavedIndexHopMap.
   Puts k in the map if it was not already present.
   Returns -1 if k was freshly added, or k's existing index if already present."
  ^long [^InterleavedIndexHopMap this k]
  (let [^ints hopidx (.-hopidx this)
        ^objects keys (.-keys this)
        h (_hash k)
        mask (dec (.-cap this))
        bkt0 (bit-and h mask)
        slot0 (* bkt0 4)
        bhash0 (aget hopidx slot0)]
    (if (zero? bhash0)
      (do (intern-at! this slot0 h k) -1)
      (let [key-index0 (aget hopidx (inc slot0))]
        (if (and (== h bhash0)
                 (let [bkey0 (aget keys key-index0)]
                   (or (identical? k bkey0) (= k bkey0))))
          key-index0
          (loop [bkt (bit-and (inc bkt0) mask)]
            (let [slot (+ (* bkt 4) 2)
                  bhash (aget hopidx slot)]
              (cond
                (zero? bhash) (do (intern-at! this slot h k) -1)
                (== h bhash)
                (let [key-index (aget hopidx (inc slot))
                      bkey (aget keys key-index)]
                  (if (or (identical? k bkey) (= k bkey))
                    key-index
                    (recur (bit-and (inc bkt) mask))))
                :else (recur (bit-and (inc bkt) mask))))))))))

(defn _oldIndex
  "Puts k in the map if it was not already present.
   Returns -1 if k was freshly added
   Returns k's index if k was already in the map.
   @param k, non-null
   @return the integer associated with k or -1"
  [this k]
  (old-index! this k))

(defn _intern
  "Puts k in the map (if not present) and assigns and returns the index associated with it
   assigns ints monotonically from 0
   @param k, non-null
   @return the integer associated with k"
  [^InterleavedIndexHopMap this k]
  (let [^ints hopidx (.-hopidx this)
        ^objects keys (.-keys this)
        h (_hash k)
        mask (dec (.-cap this))
        bkt0 (bit-and h mask)
        slot0 (* bkt0 4)
        bhash0 (aget hopidx slot0)]
    (if (zero? bhash0)
      (intern-at! this slot0 h k)
      (let [key-index0 (aget hopidx (inc slot0))]
        (if (and (== h bhash0)
                 (let [bkey0 (aget keys key-index0)]
                   (or (identical? k bkey0) (= k bkey0))))
          key-index0
          (loop [bkt (bit-and (inc bkt0) mask)]
            (let [slot (+ (* bkt 4) 2)
                  bhash (aget hopidx slot)]
              (cond
                (zero? bhash) (intern-at! this slot h k)
                (== h bhash)
                (let [key-index (aget hopidx (inc slot))
                      bkey (aget keys key-index)]
                  (if (or (identical? k bkey) (= k bkey))
                    key-index
                    (recur (bit-and (inc bkt) mask))))
                :else (recur (bit-and (inc bkt) mask))))))))))

(defn _findSlot
  [^InterleavedIndexHopMap this h]
  (let [^ints hopidx (.-hopidx this)
        mask (dec (.-cap this))
        bkt0 (bit-and h mask)
        slot0 (* bkt0 4)
        bhash0 (aget hopidx slot0)]
    (if (zero? bhash0)
      slot0
      (loop [bkt (bit-and (inc bkt0) mask)]
        (let [slot (+ (* bkt 4) 2)
              bhash (aget hopidx slot)]
          (if (zero? bhash)
            slot
            (recur (bit-and (inc bkt) mask))))))))

(defn _resize
  [^InterleavedIndexHopMap this]
  (let [^ints oldhops (.-hopidx this)
        ^objects old-keys (.-keys this)
        new-cap (* (.-cap this) 2)
        ^objects new-keys (object-array new-cap)
        ^ints new-hops (int-array (* 2 (alength oldhops)))]
    (System/arraycopy old-keys 0 new-keys 0 (alength old-keys))
    (set! (.-hopidx this) new-hops)
    (set! (.-cap this) new-cap)
    (set! (.-keys this) new-keys)
    (loop [slot 0 len (alength oldhops)]
      (when (< slot len)
        (let [item (aget oldhops slot)]
          (when-not (zero? item)
            (let [new-slot (_findSlot this item)]
              (aset new-hops new-slot item)
              (aset new-hops (inc new-slot) (aget oldhops (inc slot)))))
          (recur (+ 2 slot) len))))))

(defn hopmap
  ([] (hopmap 1024))
  ([capacity]
   (let [cap (loop [c 1] (if (< c capacity) (recur (* c 2)) c))
         hopidx (int-array (* cap 4)) ;; [hash, idx of key, collision hash, collision idx, ...]
         keys (object-array cap)]
     (InterleavedIndexHopMap. cap hopidx keys 0))))
