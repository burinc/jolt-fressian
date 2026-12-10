(ns fress.impl.adler32
  "Portable Adler-32 (RFC 1950), ported byte-for-byte from upstream's
  fress.impl.adler32. Fressian's own footer/checksum framing needs this; jolt
  has no java.util.zip.Adler32 shim, but none is needed since this algorithm
  is entirely self-contained arithmetic over a byte array.

  Upstream implements this as a cljs defrecord mutated via set! on its field —
  valid in ClojureScript, where defrecord fields compile to plain JS
  properties, but not real Clojure: only deftype fields explicitly marked
  mutable support set!. Ported here as a deftype accordingly.")

(defprotocol Adler32Protocol
  (update! [this byte] [this bytes offset length])
  (reset [this]))

(def ^:const adler32-base 65521)

(declare update-byte! update-bytes!)

(deftype Adler32 [^:unsynchronized-mutable ^long value]
  clojure.lang.IDeref
  (deref [_this] (bit-and value 0xffffffff))
  Adler32Protocol
  (update! [this byte] (update-byte! this byte))
  (update! [this bs off len] (update-bytes! this bs off len))
  (reset [this] (set! (.-value this) 1)))

(defn update-byte!
  [^Adler32 a byte]
  (let [v (.-value a)
        s1 (+ (bit-and v 0xffff) (bit-and byte 0xff))
        s1 (if (>= s1 adler32-base) (- s1 adler32-base) s1)
        s2 (+ (bit-and (bit-shift-right v 16) 0xffff) s1)
        s2 (if (>= s2 adler32-base) (- s2 adler32-base) s2)]
    (set! (.-value a) (bit-or (bit-shift-left s2 16) s1))))

(defn update-bytes!
  [^Adler32 a ^bytes bs off len]
  (let [v (.-value a)
        off (long off)
        end (+ off (long len))]
    (loop [i off
           s1 (bit-and v 0xffff)
           s2 (bit-and (bit-shift-right v 16) 0xffff)
           n 0]
      (if (< i end)
        (let [s1 (+ s1 (bit-and (aget bs i) 0xff))
              s2 (+ s2 s1)
              n (inc n)]
          (if (== n 4096)
            (recur (inc i) (rem s1 adler32-base) (rem s2 adler32-base) 0)
            (recur (inc i) s1 s2 n)))
        (set! (.-value a)
              (bit-or (bit-shift-left (rem s2 adler32-base) 16)
                      (rem s1 adler32-base)))))))

(defn adler32 [] (Adler32. 1))
