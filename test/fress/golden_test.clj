(ns fress.golden-test
  "The permanent clojure.test regression suite, run via `jolt -M:test`
  (see fress.test-runner).

  The bigint/bigdec/char/long-array samples below are upstream's own golden
  byte vectors (test/fress/samples.cljs), ported as literal byte-arrays —
  these came out of a real JVM Fressian writer originally, so asserting the
  EXACT bytes (not just 'does it roundtrip') is a check against JVM wire
  format directly, independent of bin/jvm-xcheck. They also happen to walk
  every packed-int tier boundary (0, ±1, ±32, ±64, ±256, 4096, 2^24, 2^32,
  2^40, 2^48, 2^56, Long MIN/MAX), which is exactly the part of
  fress.writer/internalWriteInt and fress.reader/internalReadInt most worth
  pinning byte-exactly.

  See bin/jvm-xcheck for the bidirectional cross-write gate against a real
  clojure.data.fressian process — this file covers what can be checked
  in-process (structure, byte-exact golden vectors, error cases); that
  script covers what can't (does jolt's OWN encoding actually mean the same
  thing to independently-written JVM code)."
  (:require [clojure.test :refer [deftest testing is]]
            [fress.api :as api]
            [fress.writer :as w]
            [fress.reader :as r]
            [fress.impl.buffer :as buf]
            [fress.impl.hopmap :as hop]
            [fress.impl.bigdec :as bd]))

(defn- write-bytes [v]
  (let [out (buf/byte-stream)
        wtr (w/writer out)]
    (w/writeObject wtr v)
    (buf/toByteArray out)))

(defn- roundtrip [v]
  (r/readObject (r/reader (write-bytes v))))

(defn- arr-eq? [a b]
  (and (= (alength a) (alength b))
       (every? true? (map = (seq a) (seq b)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(deftest primitive-roundtrip-test
  (doseq [v [nil true false 0 1 -1 42 -42 1000 -1000 100000 -100000
             10000000000 -10000000000 9223372036854775807 -9223372036854775808
             1.5 0.0 1.0 -0.0]]
    (testing (pr-str v)
      (is (= v (roundtrip v))))))

(deftest string-roundtrip-test
  (doseq [v ["" "a" "hello world" "utf-8: café 漢字 🎉"
             (apply str (repeat 100000 "x"))]] ; forces STRING_CHUNK framing
    (testing (str "len " (count v))
      (is (= v (roundtrip v))))))

(deftest collection-roundtrip-test
  (doseq [v [:foo :ns/foo 'bar \a
             [1 2 3] (list 1 2 3) #{1 2 3} {:a 1 :b 2}
             {:nested {:a [1 2 {:b #{3 4}}]}}
             [1 1 1 1 1 "repeat" "repeat" "repeat" :k :k :k]]] ; priority cache
    (testing (pr-str v)
      (is (= v (roundtrip v))))))

(deftest map-type-parity-test
  ;; clojure.data.fressian's map read handler yields a PersistentArrayMap
  ;; below 8 entries and a PersistentHashMap at or above it. Verified against
  ;; a real JVM reader; a map read off the wire must land on the same type, so
  ;; that it also iterates in the same order.
  (doseq [n (range 1 12)]
    (let [m (into {} (for [i (range n)] [(keyword (str "k" i)) i]))
          got (roundtrip m)]
      (testing (str n " entries")
        (is (= m got))
        (is (= (if (< n 8) clojure.lang.PersistentArrayMap clojure.lang.PersistentHashMap)
               (class got))))))
  (testing "an array-map read back keeps its written order"
    (is (= [:z :a :m] (keys (roundtrip (array-map :z 1 :a 2 :m 3))))))
  (testing "keywordized keys land on the same types"
    (binding [r/*keywordize-keys* true]
      (is (= clojure.lang.PersistentArrayMap (class (roundtrip {"a" 1}))))
      (is (= {:a 1} (roundtrip {"a" 1})))
      (let [big (into {} (for [i (range 8)] [(str "k" i) i]))]
        (is (= clojure.lang.PersistentHashMap (class (roundtrip big))))
        (is (= 8 (count (roundtrip big))))
        (is (every? keyword? (keys (roundtrip big))))))))

(deftest typed-array-roundtrip-test
  (is (arr-eq? (int-array [1 2 3]) (roundtrip (int-array [1 2 3]))))
  (is (arr-eq? (long-array [1 2 3]) (roundtrip (long-array [1 2 3]))))
  (is (arr-eq? (float-array [1.5 2.5]) (roundtrip (float-array [1.5 2.5]))))
  (is (arr-eq? (double-array [1.5 2.5]) (roundtrip (double-array [1.5 2.5]))))
  (is (arr-eq? (byte-array [1 2 3]) (roundtrip (byte-array [1 2 3]))))
  (is (arr-eq? (boolean-array [true false]) (roundtrip (boolean-array [true false])))))

(deftest bytes-chunking-test
  (let [v (byte-array (repeat 70000 (byte 7)))] ; forces BYTES_CHUNK framing
    (is (arr-eq? v (roundtrip v)))))

(deftest extended-type-roundtrip-test
  (let [u (java.util.UUID/randomUUID)
        re #"abc.*def"
        uri (java.net.URI. "http://example.com/path?q=1")
        d (java.util.Date.)
        bd-val (bd/bigdec 150 2)]
    (is (= u (roundtrip u)))
    (is (= (.pattern re) (.pattern (roundtrip re))))
    (is (= uri (roundtrip uri)))
    (is (= d (roundtrip d)))
    (is (= bd-val (roundtrip bd-val)))))

(deftest footer-and-checksum-test
  (let [out (buf/byte-stream)
        wtr (w/writer out)]
    (w/writeObject wtr [1 2 3])
    (w/writeFooter wtr)
    (let [rdr (r/reader (buf/toByteArray out) 0 true)]
      (is (= [1 2 3] (r/readObject rdr))))))

(defrecord Baz [x y])

(deftest record-with-custom-name-test
  (let [baz1 (Baz. 2 3)
        baz2 (Baz. 4 5)
        foobar [baz1 baz2]
        out (buf/byte-stream)
        ;; (class baz1), not the bare Baz symbol — see class-sym's docstring
        ;; in fress.writer for why.
        wtr (w/writer out :record->name {(class baz1) "baz"})]
    (w/writeObject wtr foobar)
    (let [rdr (r/reader (buf/toByteArray out) 0 false :name->map-ctor {"baz" map->Baz})]
      (is (= foobar (r/readObject rdr))))))

(deftest unknown-tag-becomes-tagged-object-test
  (let [out (buf/byte-stream)
        wtr (w/writer out)]
    (w/writeTag wtr "some-unregistered-tag" 1)
    (w/writeObject wtr 42)
    (let [rdr (r/reader (buf/toByteArray out))
          v (r/readObject rdr)]
      (is (= "some-unregistered-tag" (:tag v)))
      (is (= [42] (vec (:value v)))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Golden byte vectors, straight from a real JVM Fressian writer
;; (upstream's test/fress/samples.cljs) — every packed-int tier boundary.

;; Only values whose magnitude exceeds 64 bits: upstream's own samples also
;; cover explicitly-bigint-tagged SMALL values (e.g. (bigint 0), Long/MAX_VALUE
;; as a bigint) — but those hit the documented jolt gap in fress.impl.bigint
;; (a small bigint normalizes to plain Long, losing the 'explicitly a bigint'
;; type tag jolt would need to route it through the BIGINT wire tag instead of
;; ordinary packed-int encoding), so this writer can't currently produce the
;; golden bytes for those specific cases — not a bug in this port, a jolt
;; limitation. Revisit once jolt preserves that type identity.
(def bigint-samples
  [{:form "0xffffffffffffffff" :bytes [-58 -39 9 0 -1 -1 -1 -1 -1 -1 -1 -1]                             :value 18446744073709551615}
   {:form "i128_MAX_VALUE"     :bytes [-58 -39 16 127 -1 -1 -1 -1 -1 -1 -1 -1 -1 -1 -1 -1 -1 -1 -1]      :value 170141183460469231731687303715884105727}
   {:form "u128_MAX_VALUE"     :bytes [-58 -39 17 0 -1 -1 -1 -1 -1 -1 -1 -1 -1 -1 -1 -1 -1 -1 -1 -1]     :value 340282366920938463463374607431768211455}
   {:form "i128_MIN_VALUE"     :bytes [-58 -39 16 -128 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0]                   :value -170141183460469231731687303715884105728}])

(deftest bigint-golden-test
  (doseq [{:keys [form bytes value]} bigint-samples]
    (testing form
      (is (arr-eq? (byte-array bytes) (write-bytes value)))
      (is (== value (roundtrip value))))))

(def bigdec-samples
  [{:form "0M"      :bytes [-57 -47 0 0]     :value (bd/bigdec 0 0)}
   {:form "1M"      :bytes [-57 -47 1 0]     :value (bd/bigdec 1 0)}
   {:form "123.45M" :bytes [-57 -46 48 57 2] :value (bd/bigdec 12345 2)}
   {:form "-0.5M"   :bytes [-57 -47 -5 1]    :value (bd/bigdec -5 1)}
   {:form "12345678901234567890.12345M"
    :bytes [-57 -39 11 1 5 110 15 54 -90 68 61 -30 -33 121 5]
    :value (bd/bigdec 1234567890123456789012345 5)}])

(deftest bigdec-golden-test
  (doseq [{:keys [form bytes value]} bigdec-samples]
    (testing form
      (is (arr-eq? (byte-array bytes) (write-bytes value)))
      (is (= value (roundtrip value))))))

(def char-samples
  [{:form "\\0"       :bytes [-17 -34 99 104 97 114 1 48]        :value \0}
   {:form "\\1"       :bytes [-17 -34 99 104 97 114 1 49]        :value \1}
   {:form "\\a"       :bytes [-17 -34 99 104 97 114 1 80 97]     :value \a}
   {:form "\\\\"      :bytes [-17 -34 99 104 97 114 1 80 92]     :value \\}
   {:form "\\newline" :bytes [-17 -34 99 104 97 114 1 10]        :value \newline}
   {:form "\\o377"    :bytes [-17 -34 99 104 97 114 1 80 -1]     :value \ÿ}
   {:form "\\u6f22"   :bytes [-17 -34 99 104 97 114 1 104 111 34] :value \漢}
   {:form "\\u5b57"   :bytes [-17 -34 99 104 97 114 1 104 91 87]  :value \字}
   {:form "\\uD777"   :bytes [-17 -34 99 104 97 114 1 104 -41 119] :value \흷}
   {:form "\\ue000"   :bytes [-17 -34 99 104 97 114 1 104 -32 0]  :value \}])

(deftest char-golden-test
  (doseq [{:keys [form bytes value]} char-samples]
    (testing form
      (let [out (buf/byte-stream)
            wtr (w/writer out)]
        (w/writeAs wtr "char" value)
        (is (arr-eq? (byte-array bytes) (buf/toByteArray out)))
        (is (== (int value) (int (roundtrip value))))))))

(def long-array-samples
  [{:form "[Long/MIN_VALUE]" :bytes [176 1 -8 -128 0 0 0 0 0 0 0]  :value [-9223372036854775808]}
   {:form "[-256]"           :bytes [176 1 79 0]                  :value [-256]}
   {:form "[-64]"            :bytes [176 1 79 -64]                :value [-64]}
   {:form "[-32]"            :bytes [176 1 79 -32]                :value [-32]}
   {:form "[-2]"             :bytes [176 1 79 -2]                 :value [-2]}
   {:form "[-1]"             :bytes [176 1 -1]                    :value [-1]}
   {:form "[0]"              :bytes [176 1 0]                     :value [0]}
   {:form "[64]"             :bytes [176 1 80 64]                 :value [64]}
   {:form "[4096]"           :bytes [176 1 104 16 0]              :value [4096]}
   {:form "[16777216]"       :bytes [176 1 115 0 0 0]             :value [16777216]}
   {:form "[2^32]"           :bytes [176 1 119 0 0 0 0]           :value [4294967296]}
   {:form "[2^40]"           :bytes [176 1 123 0 0 0 0 0]         :value [1099511627776]}
   {:form "[2^48]"           :bytes [176 1 127 0 0 0 0 0 0]       :value [281474976710656]}
   {:form "[2^56]"           :bytes [176 1 -8 1 0 0 0 0 0 0 0]    :value [72057594037927936]}
   {:form "[Long/MAX_VALUE]" :bytes [176 1 -8 127 -1 -1 -1 -1 -1 -1 -1] :value [9223372036854775807]}])

(deftest long-array-golden-test
  (doseq [{:keys [form bytes value]} long-array-samples]
    (testing form
      (let [arr (long-array value)]
        (is (arr-eq? (byte-array bytes) (write-bytes arr)))
        (is (arr-eq? arr (roundtrip arr)))))))

(deftest ieee754-edge-cases-test
  (doseq [d [-1.0 -123.456 Double/MAX_VALUE Double/MIN_VALUE
             Double/POSITIVE_INFINITY Double/NEGATIVE_INFINITY]]
    (testing (str "double " d)
      (is (= (Double/doubleToRawLongBits d)
             (Double/doubleToRawLongBits (api/read (api/write d)))))))
  (testing "double NaN"
    (is (Double/isNaN (api/read (api/write Double/NaN)))))
  (testing "float-array edge cases"
    (let [fa (float-array [0.0 -0.0 1.0 -1.0 1.5 -123.5
                           Float/MAX_VALUE Float/MIN_VALUE
                           Float/POSITIVE_INFINITY Float/NEGATIVE_INFINITY Float/NaN])
          got (api/read (api/write fa))]
      (is (= (alength fa) (alength got)))
      (dotimes [i (alength fa)]
        (let [a (aget fa i)
              b (aget got i)]
          (if (Double/isNaN a)
            (is (Double/isNaN b))
            (is (= (Float/floatToRawIntBits (float a))
                   (Float/floatToRawIntBits (float b))))))))))

(deftest packed-int-boundaries-test
  (doseq [n [-9223372036854775808 -562949953421312 -562949953421311
             -2199023255552 -2199023255551 -8589934592 -8589934591
             -33554432 -33554431 -524288 -524287 -4096 -4095
             -64 -63 -2 -1 0 1 63 64 4095 4096 524287 524288
             33554431 33554432 8589934591 8589934592
             2199023255551 2199023255552 562949953421311 562949953421312
             9223372036854775807]]
    (testing (str "int " n)
      (is (= n (api/read (api/write n)))))))

(deftest api-footer-checksum-validation-test
  (let [payload {:a 1 :b "hello world" :c [1.5 2.5] :u (java.util.UUID/randomUUID)}
        bytes (api/write payload :footer? true)
        rdr (api/create-reader bytes :checksum? true)]
    (is (= payload (api/read-object rdr)))
    (r/validateFooter rdr)
    (let [corrupted (java.util.Arrays/copyOf bytes (alength bytes))]
      (aset corrupted 2 (unchecked-byte (bit-xor (aget corrupted 2) 1)))
      (let [bad-rdr (api/create-reader corrupted :checksum? true)]
        (is (thrown? Exception
              (do (api/read-object bad-rdr)
                  (r/validateFooter bad-rdr))))))))

(deftest custom-handlers-caching-and-override-test
  (testing "repeated calls with cached custom write/read handlers"
    (let [wh {java.net.URI {"uri" (fn [wtr u]
                                    (api/write-tag wtr "uri" 1)
                                    (api/write-object wtr (str "custom:" u)))}}
          rh {"uri" (fn [rdr _ _]
                      (let [s (api/read-object rdr)]
                        (java.net.URI. (subs s 7))))}
          u (java.net.URI. "http://example.com/cached")]
      (dotimes [_ 5]
        (is (= u (api/read (api/write u :handlers wh) :handlers rh))))))
  (testing "overriding a fast-path concrete class is not shadowed"
    (let [wh {String {"up" (fn [wtr s]
                             (api/write-tag wtr "up" 1)
                             (w/writeString wtr (.toUpperCase ^String s)))}}
          rh {"up" (fn [rdr _ _] (api/read-object rdr))}]
      (is (= [1 "HELLO"] (api/read (api/write [1 "hello"] :handlers wh) :handlers rh)))
      (is (= {:K "HELLO"} (api/read (api/write {:k "hello"} :handlers wh) :handlers rh)))))
  (testing "overriding a fast-path interface is not shadowed"
    (let [wh {clojure.lang.IPersistentMap
              {"tagged-map" (fn [wtr m]
                              (api/write-tag wtr "tagged-map" 1)
                              (api/write-object wtr (vec (sort-by key m))))}}
          rh {"tagged-map" (fn [rdr _ _] (into {} (api/read-object rdr)))}]
      (is (= {:a 1 :b 2} (api/read (api/write {:b 2 :a 1} :handlers wh) :handlers rh)))))
  (testing "overriding a pre-resolved read tag is respected"
    (let [rh {"key" (fn [rdr _ _]
                      (let [ns (api/read-object rdr)
                            nm (api/read-object rdr)]
                        [:custom-key ns nm]))}]
      (is (= [:custom-key "foo" "bar"] (api/read (api/write :foo/bar) :handlers rh))))))

(deftype BoxMap [m]
  clojure.lang.IPersistentMap
  (assoc [_ k v] (BoxMap. (assoc m k v)))
  (assocEx [_ k v] (BoxMap. (assoc m k v)))
  (without [_ k] (BoxMap. (dissoc m k)))
  clojure.lang.Associative
  (containsKey [_ k] (contains? m k))
  (entryAt [_ k] (find m k))
  clojure.lang.ILookup
  (valAt [_ k] (get m k))
  (valAt [_ k nf] (get m k nf))
  clojure.lang.IPersistentCollection
  (count [_] (count m))
  (cons [_ o] (BoxMap. (conj m o)))
  (empty [_] (BoxMap. {}))
  (equiv [_ o] (= m o))
  clojure.lang.Seqable
  (seq [_] (seq m)))

(deftest custom-handlers-for-collection-subtypes-test
  (testing "sorted-map custom handler preserves tag while leaving plain maps default"
    (let [wh {clojure.lang.PersistentTreeMap
              {"sorted-map" (fn [wtr m]
                              (api/write-tag wtr "sorted-map" 1)
                              (w/writeList wtr (mapcat identity m)))}}
          rh {"sorted-map" (fn [rdr _ _] (apply sorted-map (api/read-object rdr)))}
          sm (sorted-map :b 2 :a 1)
          bytes (api/write sm :handlers wh)
          tagged (api/read bytes)
          nested (api/read (api/write {:plain {:x 1} :sorted sm} :handlers wh))]
      (is (= "sorted-map" (:tag tagged)))
      (is (= [[:a 1 :b 2]] (vec (:value tagged))))
      (is (= sm (api/read bytes :handlers rh)))
      (is (instance? clojure.lang.PersistentTreeMap (api/read bytes :handlers rh)))
      (is (= {:x 1} (:plain nested)))
      (is (= "sorted-map" (:tag (:sorted nested))))))
  (testing "sorted-set custom handler preserves tag while leaving plain sets default"
    (let [wh {clojure.lang.PersistentTreeSet
              {"sorted-set" (fn [wtr s]
                              (api/write-tag wtr "sorted-set" 1)
                              (w/writeList wtr s))}}
          rh {"sorted-set" (fn [rdr _ _] (apply sorted-set (api/read-object rdr)))}
          ss (sorted-set 3 1 2)
          bytes (api/write ss :handlers wh)
          tagged (api/read bytes)
          nested (api/read (api/write {:plain #{1 2} :sorted ss} :handlers wh))]
      (is (= "sorted-set" (:tag tagged)))
      (is (= [[1 2 3]] (vec (:value tagged))))
      (is (= ss (api/read bytes :handlers rh)))
      (is (instance? clojure.lang.PersistentTreeSet (api/read bytes :handlers rh)))
      (is (= #{1 2} (:plain nested)))
      (is (= "sorted-set" (:tag (:sorted nested))))))
  (testing "MapEntry custom handler preserves tag while leaving plain vectors default"
    (let [wh {clojure.lang.MapEntry
              {"map-entry" (fn [wtr e]
                             (api/write-tag wtr "map-entry" 2)
                             (api/write-object wtr (key e))
                             (api/write-object wtr (val e)))}}
          rh {"map-entry" (fn [rdr _ _]
                            (let [k (api/read-object rdr)
                                  v (api/read-object rdr)]
                              (clojure.lang.MapEntry. k v)))}
          me (first {:a 1})
          bytes (api/write me :handlers wh)
          tagged (api/read bytes)
          nested (api/read (api/write {:plain [1 2] :entry me} :handlers wh))]
      (is (= "map-entry" (:tag tagged)))
      (is (= [:a 1] (vec (:value tagged))))
      (is (= me (api/read bytes :handlers rh)))
      (is (instance? clojure.lang.MapEntry (api/read bytes :handlers rh)))
      (is (= [1 2] (:plain nested)))
      (is (= "map-entry" (:tag (:entry nested))))))
  (testing "SubVector custom handler preserves tag while leaving plain vectors default"
    (let [sv (subvec [10 20 30 40] 1 3)
          wh {(class sv)
              {"subvec" (fn [wtr v]
                          (api/write-tag wtr "subvec" 1)
                          (w/writeList wtr v))}}
          bytes (api/write sv :handlers wh)
          tagged (api/read bytes)
          nested (api/read (api/write {:plain [1 2] :sub sv} :handlers wh))]
      (is (= "subvec" (:tag tagged)))
      (is (= [[20 30]] (vec (:value tagged))))
      (is (= [1 2] (:plain nested)))
      (is (= "subvec" (:tag (:sub nested))))))
  (testing "custom deftype implementing IPersistentMap uses its handler"
    (let [bm (BoxMap. {:x 1})
          wh {(class bm)
              {"box-map" (fn [wtr x]
                           (api/write-tag wtr "box-map" 1)
                           (api/write-object wtr (.-m ^BoxMap x)))}}
          nested (api/read (api/write {:plain {:a 1} :box bm} :handlers wh))]
      (is (= {:a 1} (:plain nested)))
      (is (= "box-map" (:tag (:box nested))))
      (is (= [{:x 1}] (vec (:value (:box nested))))))))

(deftest keyword-cache-collisions-and-reset-test
  (testing "multiple namespaces sharing the same keyword name"
    (let [v [:a/id :b/id :id :a/id :b/id :id :c/id :a/name :b/name :name]]
      (is (= v (api/read (api/write v))))))
  (testing "keyword cache beyond 32 packed priority slots and repeated batches"
    (let [kws (vec (concat (for [i (range 45)] (keyword (str "ns" (mod i 5)) (str "k" i)))
                           (for [i (range 45)] (keyword (str "ns" (mod i 5)) (str "k" i)))
                           [(keyword "") (keyword "") :a/x :a/y :a/x :a/y]))]
      (is (= kws (api/read (api/write kws))))))
  (testing "reset-caches clears writer and reader keyword caches"
    (let [out (api/byte-stream)
          wtr (api/create-writer out)]
      (api/write-object wtr [:x/k :x/k :k :k])
      (api/reset-caches wtr)
      (api/write-object wtr [:y/k :z/k :k :y/k])
      (let [rdr (api/create-reader @out)]
        (is (= [[:x/k :x/k :k :k] [:y/k :z/k :k :y/k]] (api/read-batch rdr)))))))

(deftest short-ascii-and-string-boundaries-test
  (testing "packed and multi-byte string length boundaries"
    (doseq [n [0 1 7 8 9 24 25 32 33 63 64 255 256 4095 4096 65535 65536]]
      (let [s (apply str (repeat n "a"))
            bs (api/write s)]
        (is (= s (api/read bs)) (str "ascii len " n))
        (when (< n 8)
          (is (= (+ 1 n) (alength bs)))
          (is (= (- (+ 0xDA n) 256) (aget bs 0))))
        (when (<= 8 n 63)
          (is (= (+ 2 n) (alength bs)))
          (is (= -29 (aget bs 0)))
          (is (= n (aget bs 1)))))))
  (testing "non-ASCII and control chars near short-string boundaries"
    (doseq [s ["é" "abcdefé" "abcdefgé"
               (str (apply str (repeat 23 "a")) "é")
               (str (apply str (repeat 31 "a")) "é")
               "a\u0000b\u007fc" "🎉hello🎉"]]
      (is (= s (api/read (api/write s))) (pr-str s)))))

(deftest typed-array-edges-test
  (testing "empty arrays"
    (is (zero? (alength (api/read (api/write (int-array 0))))))
    (is (zero? (alength (api/read (api/write (long-array 0))))))
    (is (zero? (alength (api/read (api/write (float-array 0))))))
    (is (zero? (alength (api/read (api/write (double-array 0))))))
    (is (zero? (alength (api/read (api/write (boolean-array 0))))))
    (is (zero? (alength (api/read (api/write (object-array 0)))))))
  (testing "double-array specials, zeros, ones, and golden bytes"
    (let [da (double-array [0.0 1.0 -0.0 1.5 -123.456
                            Double/MAX_VALUE Double/MIN_VALUE
                            Double/POSITIVE_INFINITY Double/NEGATIVE_INFINITY Double/NaN])
          bs (api/write da)
          got (api/read bs)]
      ;; 0xB1 DOUBLE_ARRAY (-79), len 10, DOUBLE_0 (-5), DOUBLE_1 (-4), DOUBLE_0 (-5), DOUBLE (-6)...
      (is (= -79 (aget bs 0)))
      (is (= 10 (aget bs 1)))
      (is (= -5 (aget bs 2)))
      (is (= -4 (aget bs 3)))
      (is (= -5 (aget bs 4)))
      (is (= -6 (aget bs 5)))
      (is (= (alength da) (alength got)))
      (dotimes [i (alength da)]
        (let [a (aget da i)
              b (aget got i)]
          (cond
            (Double/isNaN a) (is (Double/isNaN b))
            (== a 0.0) (is (== 0.0 b))
            :else (is (= (Double/doubleToRawLongBits a)
                         (Double/doubleToRawLongBits b))))))))
  (testing "object-array and int-array boundary values"
    (let [ia (int-array [-2147483648 -4096 -64 -1 0 1 63 64 4095 4096 2147483647])
          oa (object-array [nil true false 42 "hi" :a/b {:k 1}])]
      (is (arr-eq? ia (api/read (api/write ia))))
      (is (= (vec oa) (vec (api/read (api/write oa))))))))

(deftype SameHashKey [id]
  Object
  (hashCode [_] 12345)
  (equals [_ other] (and (instance? SameHashKey other) (= id (.-id ^SameHashKey other)))))

(deftest hopmap-growth-and-collisions-test
  (testing "growth from small capacity via old-index! and clear"
    (let [hm (hop/hopmap 2)]
      (is (hop/isEmpty hm))
      (dotimes [i 500]
        (is (= -1 (hop/old-index! hm (str "key-" i)))))
      (is (not (hop/isEmpty hm)))
      (dotimes [i 500]
        (is (= i (hop/old-index! hm (str "key-" i))))
        (is (= i (get hm (str "key-" i)))))
      (is (= :missing (get hm "absent" :missing)))
      (hop/clear hm)
      (is (hop/isEmpty hm))
      (dotimes [i 64]
        (is (= -1 (hop/old-index! hm (str "fresh-" i)))))
      (dotimes [i 64]
        (is (= i (hop/old-index! hm (str "fresh-" i)))))))
  (testing "deliberate hash collisions across resize"
    (let [hm (hop/hopmap 4)
          ks (mapv #(SameHashKey. %) (range 40))]
      (doseq [k ks]
        (is (= -1 (hop/old-index! hm k))))
      (doseq [[i k] (map-indexed vector ks)]
        (is (= i (hop/old-index! hm k)))
        (is (= i (hop/old-index! hm (SameHashKey. i))))
        (is (= i (get hm (SameHashKey. i))))))))

(deftest two-option-api-fast-paths-test
  (let [wh {java.net.URI {"custom/uri" (fn [wtr u]
                                         (api/write-tag wtr "custom/uri" 1)
                                         (api/write-object wtr (str u)))}}
        rh {"custom/uri" (fn [rdr _ _] (java.net.URI. (api/read-object rdr)))}
        payload {:u (java.net.URI. "urn:test:two-opt") :v [1 2.5 :a/b "hello"]}
        bs-default (api/write payload :handlers wh)
        bs-no-cs-1 (api/write payload :handlers wh :checksum? false)
        bs-no-cs-2 (api/write payload :checksum? false :handlers wh)
        bs-foot-1 (api/write payload :handlers wh :footer? true)
        bs-foot-2 (api/write payload :footer? true :handlers wh)]
    (is (arr-eq? bs-default bs-no-cs-1))
    (is (arr-eq? bs-default bs-no-cs-2))
    (is (arr-eq? bs-foot-1 bs-foot-2))
    (is (> (alength bs-foot-1) (alength bs-default)))
    (is (= payload (api/read bs-no-cs-1 :handlers rh :checksum? false)))
    (is (= payload (api/read bs-no-cs-1 :checksum? false :handlers rh)))
    (is (= payload (api/read bs-foot-1 :handlers rh :checksum? true)))
    (is (= payload (api/read bs-foot-1 :checksum? true :handlers rh)))
    (let [prefixed (byte-array (+ 4 (alength bs-default)))]
      (System/arraycopy bs-default 0 prefixed 4 (alength bs-default))
      (is (= payload (api/read prefixed :handlers rh :offset 4)))
      (is (= payload (api/read prefixed :offset 4 :handlers rh))))
    (let [baz (Baz. 7 8)
          r->n {(class baz) "baz"}
          n->c {"baz" map->Baz}
          bs-rec (api/write baz :record->name r->n)]
      (is (= baz (api/read bs-rec :handlers rh :name->map-ctor n->c)))
      (is (= baz (api/read bs-rec :name->map-ctor n->c :handlers rh))))
    (testing "duplicate option keys in 2-option call do not throw"
      (is (arr-eq? bs-default (api/write payload :handlers {} :handlers wh))))))

(deftest handler-cache-identity-and-supertype-test
  (testing "distinct handler maps with same keys never share cached decisions"
    (let [wh1 {java.net.URI {"u1" (fn [wtr u]
                                    (api/write-tag wtr "u1" 1)
                                    (api/write-object wtr (str u)))}}
          wh2 {java.net.URI {"u2" (fn [wtr u]
                                    (api/write-tag wtr "u2" 1)
                                    (api/write-object wtr (str u)))}}
          u (java.net.URI. "urn:test:id")]
      (is (= "u1" (:tag (api/read (api/write u :handlers wh1)))))
      (is (= "u2" (:tag (api/read (api/write u :handlers wh2)))))
      (is (= "u1" (:tag (api/read (api/write u :handlers wh1)))))))
  (testing "IPersistentMap, java.util.Map, and Object handlers resolve via lookup"
    (let [imap-wh {clojure.lang.IPersistentMap
                   {"imap" (fn [wtr m]
                             (api/write-tag wtr "imap" 1)
                             (api/write-object wtr (count m)))}}
          map-wh {java.util.Map
                  {"jmap" (fn [wtr m]
                            (api/write-tag wtr "jmap" 1)
                            (api/write-object wtr (.size ^java.util.Map m)))}}
          obj-wh {Object
                  {"any" (fn [wtr o]
                           (api/write-tag wtr "any" 1)
                           (w/writeString wtr (str (class o))))}}
          hm (doto (java.util.HashMap.) (.put "a" 1))]
      (is (= "imap" (:tag (api/read (api/write {:a 1} :handlers imap-wh)))))
      (is (= "imap" (:tag (api/read (api/write (sorted-map :a 1) :handlers imap-wh)))))
      (is (= "jmap" (:tag (api/read (api/write hm :handlers map-wh)))))
      (is (= {:a 1} (api/read (api/write {:a 1} :handlers map-wh))))
      (is (= "any" (:tag (api/read (api/write (Object.) :handlers obj-wh)))))
      (is (= {:a 1} (api/read (api/write {:a 1} :handlers obj-wh)))))))
