(ns fress-bench
  "Cross-runtime Fressian micro-benchmark (Jolt vs JVM clojure.data.fressian).

  Usage:
    jolt run bench/fress_bench.cljc [bench-id ...]
    /path/to/jolt run bench/fress_bench.cljc [bench-id ...]
    clojure -Sdeps '{:deps {org.clojure/data.fressian {:mvn/version \"1.0.0\"}}}' -M bench/fress_bench.cljc [bench-id ...]

  Measures in-process median us/op over multiple runs after warmup."
  #?(:jolt (:require [fress.api :as fress])
     :clj  (:require [clojure.data.fressian :as fress]))
  #?(:clj (:import [java.io ByteArrayInputStream]
                   [org.fressian.handlers WriteHandler ReadHandler]
                   [org.fressian.impl BytesOutputStream])))

(defn median [xs]
  (let [s (vec (sort xs))
        n (count s)]
    (if (odd? n)
      (nth s (quot n 2))
      (/ (+ (nth s (dec (quot n 2))) (nth s (quot n 2))) 2.0))))

(defn bench
  [id warmups runs iters f]
  (let [check (atom nil)]
    (dotimes [_ warmups]
      (dotimes [_ iters]
        (reset! check (f))))
    (let [us-per-op
          (mapv (fn [_]
                  (let [t0 (System/nanoTime)]
                    (dotimes [_ iters]
                      (reset! check (f)))
                    (/ (double (- (System/nanoTime) t0)) (* 1000.0 iters))))
                (range runs))
          med (median us-per-op)
          mn (apply min us-per-op)
          mx (apply max us-per-op)]
      (printf "%-26s median=%8.2f us/op  min=%8.2f  max=%8.2f  check=%s\n"
              id med mn mx (pr-str @check))
      (flush)
      {:id id :median med :min mn :max mx :check @check :runs us-per-op})))

;; --- Custom class-keyed handlers (compatible with both Jolt and JVM) --------

#?(:jolt
   (do
     (def custom-write-handlers
       {java.net.URI
        {"custom/uri"
         (fn [w u]
           (fress/write-tag w "custom/uri" 1)
           (fress/write-object w (.toString ^java.net.URI u)))}})
     (def custom-read-handlers
       {"custom/uri"
        (fn [rdr _tag _n]
          (java.net.URI. (fress/read-object rdr)))})
     (defn encode-default ^bytes [x] (fress/write x))
     (defn encode-handlers ^bytes [x] (fress/write x :handlers custom-write-handlers))
     (defn encode-grain-opts ^bytes [x] (fress/write x :handlers custom-write-handlers :checksum? false))
     (defn decode-default [bs] (fress/read bs))
     (defn decode-handlers [bs] (fress/read bs :handlers custom-read-handlers)))
   :clj
   (do
     (def jvm-write-handlers
       (-> (merge fress/clojure-write-handlers
                  {java.net.URI
                   {"custom/uri"
                    (reify WriteHandler
                      (write [_ w u]
                        (.writeTag w "custom/uri" 1)
                        (.writeObject w (.toString ^java.net.URI u))))}})
           fress/associative-lookup
           fress/inheritance-lookup))
     (def jvm-read-handlers
       (fress/associative-lookup
        (merge fress/clojure-read-handlers
               {"custom/uri"
                (reify ReadHandler
                  (read [_ rdr _tag _n]
                    (java.net.URI. ^String (.readObject rdr))))})))
     (defn encode-default ^bytes [x]
       (let [bos (BytesOutputStream.)
             w (fress/create-writer bos)]
         (fress/write-object w x)
         (.toByteArray bos)))
     (defn encode-handlers ^bytes [x]
       (let [bos (BytesOutputStream.)
             w (fress/create-writer bos :handlers jvm-write-handlers)]
         (fress/write-object w x)
         (.toByteArray bos)))
     (defn encode-grain-opts ^bytes [x]
       (encode-handlers x))
     (defn decode-default [^bytes bs]
       (fress/read-object (fress/create-reader (ByteArrayInputStream. bs) :checksum? false)))
     (defn decode-handlers [^bytes bs]
       (fress/read-object (fress/create-reader (ByteArrayInputStream. bs) :checksum? false :handlers jvm-read-handlers)))))

;; --- Datasets ---------------------------------------------------------------

(defn make-event [i]
  {:event/id (java.util.UUID. 0x0123 (long i))
   :event/timestamp (java.util.Date. (+ 1733745600000 (* 1000 i)))
   :event/type (keyword "bench" (str "e" (mod i 10)))
   :event/tags #{[:item (java.util.UUID. 0x0123456789abcdef (long i))]}
   :item-id (java.util.UUID. 0x0123456789abcdef (long i))
   :seq i
   :name (str "item " i)
   :amount (* 1.5 (double (mod i 1000)))
   :labels [:alpha :beta]})

(def sample-event (make-event 1))
(def sample-event-custom
  (assoc sample-event :event/source (java.net.URI. "urn:grain:event:1")))

(def events-100 (mapv make-event (range 100)))
(def doubles-1000 (mapv #(* 1.25 (double %)) (range 1000)))
(def double-arr-1000 (double-array doubles-1000))

(def event-bytes (encode-default sample-event))
(def event-custom-bytes (encode-handlers sample-event-custom))
(def bulk-100-bytes (encode-default events-100))
(def bulk-100-each-bytes (mapv encode-default events-100))
(def doubles-1000-bytes (encode-default doubles-1000))
(def double-arr-1000-bytes (encode-default double-arr-1000))

(defn- check-event [ev]
  [(:seq ev) (:event/type ev) (:amount ev) (count (:labels ev))])

(def all-benches
  [["encode-event"            5000 #(alength (encode-default sample-event))]
   ["encode-event-handlers"   5000 #(alength (encode-handlers sample-event))]
   ["encode-event-grain-opts" 5000 #(alength (encode-grain-opts sample-event))]
   ["encode-event-custom-val" 5000 #(alength (encode-handlers sample-event-custom))]
   ["decode-event"            5000 #(check-event (decode-default event-bytes))]
   ["decode-event-handlers"   5000 #(let [e (decode-handlers event-custom-bytes)]
                                      [(check-event e) (.toString ^java.net.URI (:event/source e))])]
   ["encode-bulk-100"          100 #(alength (encode-default events-100))]
   ["decode-bulk-100"          100 #(let [xs (decode-default bulk-100-bytes)]
                                      [(count xs) (:seq (nth xs 99))])]
   ["encode-bulk-100-each"     100 #(reduce (fn [acc e] (+ acc (alength (encode-handlers e)))) 0 events-100)]
   ["decode-bulk-100-each"     100 #(reduce (fn [acc bs] (+ acc (:seq (decode-handlers bs)))) 0 bulk-100-each-bytes)]
   ["encode-doubles-1000"      200 #(alength (encode-default doubles-1000))]
   ["decode-doubles-1000"      200 #(let [xs (decode-default doubles-1000-bytes)]
                                      [(count xs) (nth xs 999)])]
   ["encode-double-arr-1000"   200 #(alength (encode-default double-arr-1000))]
   ["decode-double-arr-1000"   200 #(let [^doubles a (decode-default double-arr-1000-bytes)]
                                      [(alength a) (aget a 999)])]])

(defn -main [& args]
  (let [wanted (when (seq args) (set args))
        runtime #?(:jolt "jolt" :clj "jvm")
        warmups 3
        runs 7]
    (println (str "=== fressian bench (" runtime ", warmups=" warmups ", runs=" runs ") ==="))
    (doseq [[id iters f] all-benches]
      (when (or (nil? wanted) (contains? wanted id))
        (bench id warmups runs iters f)))))

(apply -main *command-line-args*)
