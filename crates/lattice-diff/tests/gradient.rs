//! The `f::grad` contract (§10): `(primals…, grads…)`, Revolve under a memory
//! bound, and the `E6004` refusal for a non-differentiable target.

use lattice_diff::expr::{DiffError, Expr, NondiffReason};
use lattice_diff::revolve::{revolve_schedule, Step};
use lattice_diff::vjp::{central_difference, eval, vjp};
use lattice_diff::{snapshot_count, within_fast_tolerance};

/// `f(a, b) = ln(exp(a) + b²) · sqrt(a² + 1)`, a body with both an `FMA`-shaped
/// multiply-add and a reduction.
fn body() -> Expr {
    let inner = Expr::ln(Expr::add(
        Expr::exp(Expr::Param(0)),
        Expr::mul(Expr::Param(1), Expr::Param(1)),
    ));
    let scale = Expr::sqrt(Expr::add(
        Expr::mul(Expr::Param(0), Expr::Param(0)),
        Expr::Const(1.0),
    ));
    Expr::Sum(vec![Expr::mul(inner, scale), Expr::Const(0.0)])
}

#[test]
fn grad_returns_primals_and_gradients() {
    let e = body();
    let params = [0.3, 1.4];
    let primal = eval(&e, &params).expect("primal");
    let grads = vjp(&e, &params).expect("grad");
    assert_eq!(grads.len(), params.len());
    assert!(primal.is_finite());
    for (i, g) in grads.iter().enumerate() {
        let fd = central_difference(&e, &params, i, 1e-6).expect("fd");
        assert!(
            within_fast_tolerance(*g, fd),
            "param {i}: ad {g} vs fd {fd} (primal {primal})"
        );
    }
}

#[test]
fn the_gradient_of_a_linear_map_is_its_coefficient() {
    let e = Expr::add(
        Expr::mul(Expr::Param(0), Expr::Const(3.0)),
        Expr::mul(Expr::Param(1), Expr::Const(-2.0)),
    );
    assert_eq!(vjp(&e, &[0.0, 0.0]).unwrap(), vec![3.0, -2.0]);
}

#[test]
fn a_nested_chain_rule_composes() {
    // f(x) = sqrt(ln(x)) ; f'(x) = 1 / (2·sqrt(ln x)·x)
    let e = Expr::sqrt(Expr::ln(Expr::Param(0)));
    let x = 4.0f64;
    let g = vjp(&e, &[x]).unwrap()[0];
    let expect = 1.0 / (2.0 * x.ln().sqrt() * x);
    assert!((g - expect).abs() < 1e-12, "{g} vs {expect}");
}

#[test]
fn revolve_keeps_memory_logarithmic_over_a_long_loop() {
    for steps in [1u32, 8, 1024, 65_536] {
        let sched = revolve_schedule(steps);
        let budget = snapshot_count(steps) as usize;
        assert!(
            sched.plan.iter().filter(|s| **s == Step::Snapshot).count() <= budget,
            "N={steps} exceeds the snapshot budget {budget}"
        );
        assert!(sched.peak_snapshots() <= budget);
        assert!(sched.recomputations() <= budget.max(1));
        // The plan always covers every forward step exactly once.
        let advances = sched
            .plan
            .iter()
            .filter(|s| matches!(s, Step::Snapshot | Step::Advance))
            .count();
        assert_eq!(advances, steps as usize);
    }
}

#[test]
fn a_kinked_or_casting_target_is_refused_with_e6004() {
    for reason in [
        NondiffReason::Kink("floor".into()),
        NondiffReason::Kink("round".into()),
        NondiffReason::Cast,
        NondiffReason::ControlFlow,
        NondiffReason::Impure("sql::insert".into()),
        NondiffReason::Capture,
    ] {
        let e = Expr::add(Expr::Param(0), Expr::Nondiff(reason.clone()));
        let err = vjp(&e, &[1.0]).expect_err("must refuse");
        assert_eq!(err.diagnostic().code.code(), "E6004");
        assert!(matches!(
            err,
            lattice_diff::EvalError::Diff(DiffError::Nondiff(_))
        ));
    }
}

#[test]
fn a_shape_mismatch_is_e6003() {
    let e = Expr::Reshape {
        inner: Box::new(Expr::Param(0)),
        from: vec![6],
        to: vec![4],
    };
    let err = vjp(&e, &[1.0]).expect_err("6 elements cannot become 4");
    assert_eq!(err.diagnostic().code.code(), "E6003");
    // A shape-preserving reshape of a one-element tensor differentiates to the
    // identity on the cotangent; a bigger tensor goes through the tensor path.
    let ok = Expr::Reshape {
        inner: Box::new(Expr::Param(0)),
        from: vec![1],
        to: vec![1, 1],
    };
    assert_eq!(vjp(&ok, &[0.0]).expect("reshape"), vec![1.0]);
}
