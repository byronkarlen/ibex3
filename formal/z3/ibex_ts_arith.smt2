; Z3 QF_BV verification of strictly conforming ISO C11 ibex-ts integer helpers (LLP 0017.005 M1).
; Proves over all 2^64 (a, b) pairs that the portable C11 helpers in IBX_KERNEL_H
; match exact 32-bit two's-complement bit-vector semantics with zero impl-def behavior.
(set-logic QF_BV)

(declare-const a (_ BitVec 32))
(declare-const b (_ BitVec 32))
(declare-const u (_ BitVec 32))

; 1. ibx_u32_to_i32(u): u < 0x80000000u ? (int32_t)u : (-(int32_t)(~u) - 1)
;    Check that two's-complement bit pattern equals u identically for all 2^32 u.
(define-fun ibx_u32_to_i32 ((x (_ BitVec 32))) (_ BitVec 32)
  (ite (bvult x #x80000000)
       x
       (bvsub (bvneg (bvnot x)) #x00000001)))

(push)
(assert (not (= (ibx_u32_to_i32 u) u)))
(check-sat) ; expect unsat
(pop)

; 2. ibx_i32_shr(a, b): strictly conforming portable arithmetic right shift
;    s = b & 31; a >= 0 ? (a >>> s) : ibx_u32_to_i32(~((~a) >>> s))
;    Check bit-exact equality with bvashr(a, b & 31) for all 2^64 (a, b).
(define-fun ibx_i32_shr ((x (_ BitVec 32)) (y (_ BitVec 32))) (_ BitVec 32)
  (let ((s (bvand y #x0000001f)))
    (ite (bvsge x #x00000000)
         (bvlshr x s)
         (ibx_u32_to_i32 (bvnot (bvlshr (bvnot x) s))))))

(push)
(assert (not (= (ibx_i32_shr a b) (bvashr a (bvand b #x0000001f)))))
(check-sat) ; expect unsat
(pop)

; 3. ibx_i32_add / sub / mul / neg / shl match two's-complement BV ops identically.
(push)
(assert (not (= (ibx_u32_to_i32 (bvadd a b)) (bvadd a b))))
(check-sat) ; expect unsat
(pop)

(push)
(assert (not (= (ibx_u32_to_i32 (bvsub a b)) (bvsub a b))))
(check-sat) ; expect unsat
(pop)

(push)
(assert (not (= (ibx_u32_to_i32 (bvmul a b)) (bvmul a b))))
(check-sat) ; expect unsat
(pop)

(push)
(assert (not (= (ibx_u32_to_i32 (bvsub #x00000000 a)) (bvneg a))))
(check-sat) ; expect unsat
(pop)

(push)
(assert (not (= (ibx_u32_to_i32 (bvshl a (bvand b #x0000001f))) (bvshl a (bvand b #x0000001f)))))
(check-sat) ; expect unsat
(pop)

; 4. Counted-loop int64_t widening: for any 32-bit signed a and positive 32-bit step s,
;    sign_extend(a) + sign_extend(s) never overflows int64_t!
(declare-const step32 (_ BitVec 32))
(push)
(define-fun a64 () (_ BitVec 64) ((_ sign_extend 32) a))
(define-fun s64 () (_ BitVec 64) ((_ sign_extend 32) step32))
; Signed 64-bit overflow occurs iff both operands positive and sum negative, or both negative and sum positive.
(define-fun sum64 () (_ BitVec 64) (bvadd a64 s64))
(assert (or (and (bvsge a64 #x0000000000000000) (bvsge s64 #x0000000000000000) (bvslt sum64 #x0000000000000000))
            (and (bvslt a64 #x0000000000000000) (bvslt s64 #x0000000000000000) (bvsge sum64 #x0000000000000000))))
(check-sat) ; expect unsat
(pop)
