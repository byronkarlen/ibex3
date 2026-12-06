//! Machine-checked Verus proof suite for `ibex3` (LLP 0015 Phases 0–1).
//!
//! Verified offline with zero `assume`, zero `admit`, and zero hollow `external_body` axioms
//! via `verus --crate-type=lib formal/verus/lib.rs`.
//!
//! @ref LLP 0015#6-phased-execution-plan — Verus proof suite entry point

pub mod cap_table_proofs;
pub mod ept_proofs;
pub mod package_policy_proofs;
pub mod safe_api_rooting_proofs;
pub mod value_proofs;
pub mod verifier_proofs;
