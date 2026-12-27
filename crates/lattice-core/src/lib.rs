//! `lattice-core` — TCB-Core (SPEC §6.1). Linearity/IFC residuals, total
//! normalisation, cost algebra and the single certificate checker.
//!
//! This crate is `#![forbid(unsafe_code)]`, has no I/O, no JSON, no solver or
//! backend dependency, and holds no knowledge of surface sugar.
#![forbid(unsafe_code)]

pub mod cert_check;
pub mod cost;
pub mod linear_ifc;
pub mod nbe;
pub mod reduce;
pub mod term;

pub use cert_check::{
    check_arr, check_capture, check_const, check_effect, check_ffi_boundary,
    check_ffi_boundary_with, check_predicate, check_proof, check_strand, check_visibility,
    derive_predicate, verify_bundle, ArrCert, ArrModel, ArrRule, AxiomApp, BitCert, BitFact,
    BitRule, BundleError, BundleItem, Capture, CaptureCert, CaptureMode, CertError, CongCert,
    CongStep, ConstCert, EffectCert, Farkas, FfiBoundaryCert, FfiSlot, FfiSlotKind, LemmaFact,
    LemmaTable, LiaTree, PredicateCert, ProductCert, ProofCert, ProofCertBundle, SepCert, SetCert,
    SetFact, SetRule, StrandCert, TypeDefEnv, VisKind, VisibilityCert,
};
pub use cost::{body_runs, iter_count, Cost, CostCert, IterFact, Monomial, Poly, Progress};
pub use linear_ifc::{
    check_control_label, check_flow, BindState, BorrowGraph, EffectSet, Label, LinearError,
    Residual,
};
pub use nbe::{round_up, Fuel, Ghost, NbeEnv, NbeError, Shape, Value};
pub use reduce::{reduction_plan, ReduceStep};
pub use term::{
    Constraint, Fraction, Goal, Interval, LinExpr, MonoidProp, ProductGoal, RLinExpr, Summary,
    VarRange,
};
