(ns fress.impl.table
  "Ported from upstream's fress.impl.table — a flat key/value lookup table
  for tag/type -> handler-fn dispatch, kept as a linear scan rather than a
  real hashmap (small, fixed at setup time, and this is exactly what
  upstream's own doc comment says it's for: 'faster than cljs hashmaps and
  drags in much less code').

  Upstream backs this with a plain, in-place-mutated JS array (.indexOf,
  .push) and extends bare `Object` with methods literally named `set`/`keys`
  — meaningless to port 1:1 since only `?get`/`add-handlers` are ever
  actually called from reader.cljs/writer.cljs (`set`/`keys` are unused
  outside this file), and shadowing clojure.core/set and clojure.core/keys
  at the top level would be an unforced, confusing mistake. So this keeps
  only the two methods that are actually part of the API — `?get` and
  `add-handlers`, dot-invokable exactly like upstream, via a protocol — and
  backs the table with an immutable persistent vector held in a mutable
  field rather than a mutated array: `from-table`'s copy-on-write contract
  (a derived table's handlers can't affect the table it was built from) then
  falls out for free from the vector's own immutability, instead of needing
  upstream's explicit `.slice`.")

(defprotocol IHandlerTable
  (?get [this k])
  (add-handlers [this handlers])
  (entries [this] "the table's [k v k v ...] vector, for callers (like
    fress.writer's inheritance-lookup builder) that need to scan the keys
    themselves rather than look one up"))

(defn- key-index
  "The position of key k in the [k v k v ...] vector v, or -1. Steps over the
  keys only: a handler fn is never a key, so it is never compared."
  [v k]
  (loop [i 0]
    (cond
      (>= i (count v)) -1
      (= (nth v i) k) i
      :else (recur (+ i 2)))))

;; The table is the ordered [k v k v ...] vector, which `entries` hands out and
;; the writer's inheritance lookup scans in order, plus a map from key to handler
;; for `?get`. The writer asks `?get` with a class for every value it writes, so
;; a linear scan there made handler lookup most of a write: on jolt, comparing a
;; class with `=` against every key and every handler fn of the table was ~70%
;; of the CPU of a datahike commit. Upstream's JS `.indexOf` compares by identity
;; and is cheap; a hash lookup is what keeps it cheap here. Both fields are
;; persistent values, so a derived table still cannot affect the one it was
;; built from.
(defn- table-set! [table k v]
  (let [a (.-a table)]
    (if (contains? (.-m table) k)
      (set! (.-a table) (assoc a (inc (key-index a k)) v))
      (set! (.-a table) (conj a k v)))
    (set! (.-m table) (assoc (.-m table) k v))
    table))

(defn- add-handler [table [k handler]]
  (if (coll? k)
    ;; allow multiple keys pointing to same handler
    (reduce (fn [t k] (table-set! t k handler)) table k)
    (table-set! table k handler)))

(deftype HandlerTable [^:unsynchronized-mutable a ^:unsynchronized-mutable m]
  IHandlerTable
  (?get [_this k] (get m k))
  (add-handlers [this handlers] (reduce add-handler this handlers))
  (entries [_this] a))

(defn- index-map
  "key -> handler for a [k v k v ...] vector; the first occurrence of a key
  wins, as the scan this replaces found it first."
  [a]
  (reduce (fn [m [k v]] (if (contains? m k) m (assoc m k v)))
          {} (partition 2 a)))

(defn from-array [arr] (let [a (vec arr)] (HandlerTable. a (index-map a))))
(defn from-table [t] (HandlerTable. (.-a ^HandlerTable t) (.-m ^HandlerTable t)))
(defn as-map [t] (.-m ^HandlerTable t))
