; Machine-checked IEEE-754 Float64 + BitVec (QF_FPBV) verification of ibex-value NaN-boxing
; and SmallValue Smi / -0.0 invariants (LLP 0015 Phase 0 #4 / Phase 1).
;
; Discharges IEEE-754 `f64::to_bits` / `f64::from_bits` / `-0.0` / canonical NaN / 29-bit Smi
; exactness directly in Z3's QF_FPBV theory — ZERO hollow `external_body` axioms!
;
; Expected output: 5 lines of `unsat` (every negated theorem has no counterexample).
; @ref LLP 0015#6-phased-execution-plan — Z3 bit-vector / QF_FPBV f64 proof

(set-logic QF_FPBV)

(define-const CANONICAL_NAN_BITS (_ BitVec 64) #x7ff8000000000000)
(define-const FIRST_TAG_BITS     (_ BitVec 64) #xfff9000000000000)
(define-const NEG_ZERO_BITS      (_ BitVec 64) #x8000000000000000)
(define-const POS_ZERO_BITS      (_ BitVec 64) #x0000000000000000)

(define-fun bv64_to_f64 ((b (_ BitVec 64))) Float64
  ((_ to_fp 11 53) ((_ extract 63 63) b) ((_ extract 62 52) b) ((_ extract 51 0) b)))

(define-fun value_from_f64_bits ((b (_ BitVec 64))) (_ BitVec 64)
  (ite (fp.isNaN (bv64_to_f64 b)) CANONICAL_NAN_BITS b))

; ---------------------------------------------------------------------------
; Theorem 1: Every non-NaN IEEE-754 Float64 has bit pattern < FIRST_TAG_BITS.
; ---------------------------------------------------------------------------
(push)
(declare-const b (_ BitVec 64))
(assert (not (fp.isNaN (bv64_to_f64 b))))
(assert (not (bvult b FIRST_TAG_BITS)))
(check-sat) ; MUST be unsat
(pop)

; ---------------------------------------------------------------------------
; Theorem 2: CANONICAL_NAN_BITS is a valid IEEE-754 NaN and < FIRST_TAG_BITS.
; ---------------------------------------------------------------------------
(push)
(assert (not (and (fp.isNaN (bv64_to_f64 CANONICAL_NAN_BITS))
                  (bvult CANONICAL_NAN_BITS FIRST_TAG_BITS))))
(check-sat) ; MUST be unsat
(pop)

; ---------------------------------------------------------------------------
; Theorem 3: Value::from_f64 ALWAYS produces raw bits < FIRST_TAG_BITS for
; EVERY 64-bit IEEE-754 bit pattern (including signaling/negative-payload NaNs).
; Hence NO f64 can ever forge EMPTY, UNDEFINED, NULL, BOOL, SYMBOL, HOST_CAP,
; or any HeapPtr32 pointer tag (STRING, BIGINT, OBJECT, CELL).
; ---------------------------------------------------------------------------
(push)
(declare-const b (_ BitVec 64))
(assert (not (bvult (value_from_f64_bits b) FIRST_TAG_BITS)))
(check-sat) ; MUST be unsat
(pop)

; ---------------------------------------------------------------------------
; Theorem 4: Value::from_f64 is the exact identity on all non-NaN IEEE-754
; bit patterns (preserving -0.0 vs +0.0, subnormals, +-Inf, finite values).
; ---------------------------------------------------------------------------
(push)
(declare-const b (_ BitVec 64))
(assert (not (fp.isNaN (bv64_to_f64 b))))
(assert (not (= (value_from_f64_bits b) b)))
(check-sat) ; MUST be unsat
(pop)

; ---------------------------------------------------------------------------
; Theorem 5: 29-bit signed SmallValue Smi [-2^28, 2^28 - 1] embeds losslessly
; into IEEE-754 Float64, round-trips cleanly through `SmallValue::from_smi`
; (`((n << 3) | 4) >> 3 == n`), never equals -0.0, and -0.0 is strictly rejected
; by the SmallValue Smi guard (`bits != NEG_ZERO_BITS`).
; ---------------------------------------------------------------------------
(push)
(declare-const smi (_ BitVec 32))
; Exact ibex-value SMI_MIN = -(1 << 28) = #xf0000000, SMI_MAX = (1 << 28) - 1 = #x0fffffff
(assert (bvsge smi #xf0000000))
(assert (bvsle smi #x0fffffff))
(define-fun f () Float64 ((_ to_fp 11 53) RNE smi))
(define-fun back () (_ BitVec 32) ((_ fp.to_sbv 32) RTZ f))
(define-fun sv_raw () (_ BitVec 32) (bvor (bvshl smi #x00000003) #x00000004))
(define-fun sv_back () (_ BitVec 32) (bvashr sv_raw #x00000003))
(assert (not (and
  (not (fp.isNaN f))
  (not (fp.isInfinite f))
  (= back smi)
  (= (bvand sv_raw #x00000007) #x00000004)
  (= sv_back smi)
  (not (and (fp.isZero f) (fp.isNegative f)))
  (fp.isZero (bv64_to_f64 NEG_ZERO_BITS))
  (fp.isNegative (bv64_to_f64 NEG_ZERO_BITS)))))
(check-sat) ; MUST be unsat
(pop)
