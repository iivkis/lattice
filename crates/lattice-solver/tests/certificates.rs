//! End-to-end certificate tests: every tactic's certificate is re-checked by
//! the TCB (`lattice-core`) exactly as a build would check it (SPEC §6.2).

use lattice_core::{
    check_proof, ArrRule, CongCert, CongStep, Cost, CostCert, LemmaTable, LinExpr, Poly,
    ProductGoal, ProofCert, SepCert, SetCert, SetFact, SetRule, VarRange,
};
use lattice_solver::interval::{prove_bit, BitDomain, BitObligation};
use lattice_solver::tactics::{solve, Obligation, SolveOutcome, Tactic};
use lattice_solver::{Budget, Goal};

fn index_goal(hi: i128, concl: i128) -> Goal {
    Goal::new(format!("i <= {concl}"))
        .with_range(
            "i",
            VarRange {
                lo: Some(0),
                hi: Some(hi),
                integer: true,
            },
        )
        .with_conclusion(LinExpr::var("i").sub(&LinExpr::constant(concl)))
}

fn accepted(ob: &Obligation) -> lattice_core::ProofCert {
    match solve(ob) {
        SolveOutcome::Proved(cert) => {
            check_proof(&ob.goal, &cert, &ob.lemmas).expect("TCB must accept the certificate");
            cert
        }
        SolveOutcome::Rejected(r) => panic!("unexpected reject: {r}"),
    }
}

#[test]
fn fin_index_bound_is_proved_by_lia() {
    let goal = index_goal(7, 7);
    let ob = Obligation::new(goal, Tactic::Lia);
    let cert = accepted(&ob);
    assert_eq!(cert.kind(), "FarkasLia");
}

#[test]
fn off_by_one_index_is_rejected_with_cegss() {
    let goal = index_goal(7, 6);
    let ob = Obligation::new(goal, Tactic::Lia);
    match solve(&ob) {
        SolveOutcome::Rejected(r) => {
            assert_eq!(r.label(), "E2002/UNPROVABLE");
            let ce = r.counterexample.as_ref().expect("a counterexample exists");
            assert!(ce.assignments["i"] > 6);
            let line = r.format_cegss("proc/blk.lat", 42, "i < 7");
            assert!(line.starts_with("◄ ⚠ REJECT proc/blk.lat:42 [E2002/UNPROVABLE]"));
            assert!(line.contains("CE:"));
        }
        SolveOutcome::Proved(_) => panic!("false index bound must not be proved"),
    }
}

#[test]
fn branch_and_cut_closes_integer_gap() {
    // 3x <= 4 over integers implies x <= 1, but not over the rationals.
    let goal = Goal::new("3x <= 4 ⊢ x <= 1")
        .assume(
            LinExpr::var("x").scale(3).sub(&LinExpr::constant(4)),
            "3x<=4",
        )
        .with_conclusion(LinExpr::var("x").sub(&LinExpr::constant(1)));
    let ob = Obligation::new(goal, Tactic::Lia);
    let cert = accepted(&ob);
    assert_eq!(cert.kind(), "FarkasLia");
}

#[test]
fn bv_mask_bound_is_proved_by_bit() {
    let goal = Goal::new("x & 0xFF <= 255")
        .with_range(
            "x",
            VarRange {
                lo: Some(0),
                hi: Some(65535),
                integer: true,
            },
        )
        .with_conclusion(LinExpr::var("m").sub(&LinExpr::constant(255)));
    let obs = vec![
        BitObligation {
            var: "x".into(),
            domain: BitDomain::Range,
        },
        BitObligation {
            var: "m".into(),
            domain: BitDomain::AndMask {
                src: "x".into(),
                bits: 8,
            },
        },
    ];
    let cert = prove_bit(&goal, &obs).expect("mask certificate");
    check_proof(&goal, &cert, &LemmaTable::default()).expect("re-check");
    assert_eq!(cert.kind(), "BitInterval");
}

#[test]
fn set_membership_certificate() {
    let goal = Goal::new("i ∈ Fin[8] ⇒ i <= 7")
        .with_conclusion(LinExpr::var("i").sub(&LinExpr::constant(7)));
    let ob = Obligation {
        set_facts: vec![SetFact {
            target: "i".into(),
            pieces: vec![(0, 7)],
            rule: SetRule::FinRange(8),
        }],
        ..Obligation::new(goal, Tactic::Set)
    };
    let cert = accepted(&ob);
    assert_eq!(cert.kind(), "SetNorm");
    let _ = SetCert { facts: vec![] };
}

#[test]
fn separation_partition_certificate() {
    let goal = Goal::new("region split");
    let ob = Obligation {
        sep: Some(SepCert {
            pieces: vec![(0, 63), (64, 127)],
            total: Some((0, 127)),
        }),
        ..Obligation::new(goal, Tactic::Sep)
    };
    let cert = accepted(&ob);
    assert_eq!(cert.kind(), "SepInterval");
}

#[test]
fn array_read_over_write_certificate() {
    let goal = Goal::new("arr write then read");
    let ob = Obligation {
        arr: Some(lattice_solver::tactics::ArrQuery {
            steps: vec![
                ArrRule::Write { index: 3, value: 9 },
                ArrRule::Write { index: 4, value: 7 },
            ],
            read_index: 3,
            expected: 9,
        }),
        ..Obligation::new(goal, Tactic::Arr)
    };
    let cert = accepted(&ob);
    assert_eq!(cert.kind(), "ArrFrame");
}

#[test]
fn congruence_chain_certificate() {
    // Hypotheses: x - y = 0 and y - z = 0, conclusion x - z = 0.
    let goal = Goal::new("x = y, y = z ⊢ x = z")
        .assume(LinExpr::var("x").sub(&LinExpr::var("y")), "x=y")
        .assume(LinExpr::var("y").sub(&LinExpr::var("z")), "y=z")
        .with_conclusion(LinExpr::var("x").sub(&LinExpr::var("z")));
    let ob = Obligation {
        cong: Some(CongCert {
            steps: vec![
                CongStep::Hypothesis(0),
                CongStep::Hypothesis(1),
                CongStep::Transitivity(0, 1),
            ],
            conclusion: LinExpr::var("x").sub(&LinExpr::var("z")),
        }),
        ..Obligation::new(goal, Tactic::Cong)
    };
    let cert = accepted(&ob);
    assert_eq!(cert.kind(), "CongChain");
}

#[test]
fn one_sided_congruence_hypothesis_cannot_be_symmetrized() {
    let x = LinExpr::var("x");
    let goal = Goal::new("x <= 0 does not imply -x <= 0")
        .assume(x.clone(), "x <= 0")
        .with_conclusion(x.clone().neg());
    let cert = ProofCert::CongChain(CongCert {
        steps: vec![CongStep::Hypothesis(0), CongStep::Symmetry(0)],
        conclusion: x.clone().neg(),
    });
    assert!(check_proof(&goal, &cert, &LemmaTable::default()).is_err());

    let mismatched_goal = goal.with_conclusion(LinExpr::constant(1));
    let mismatched_cert = ProofCert::CongChain(CongCert {
        steps: vec![CongStep::Hypothesis(0)],
        conclusion: x.clone(),
    });
    assert!(check_proof(
        &mismatched_goal,
        &mismatched_cert,
        &LemmaTable::default()
    )
    .is_err());
}

#[test]
fn paired_equality_hypotheses_can_be_symmetrized() {
    let x = LinExpr::var("x");
    let y = LinExpr::var("y");
    let diff = x.clone().sub(&y);
    let goal = Goal::new("x = y entails y = x")
        .assume(diff.clone(), "x <= y")
        .assume(diff.clone().neg(), "y <= x")
        .with_conclusion(y.sub(&x));
    let cert = ProofCert::CongChain(CongCert {
        steps: vec![CongStep::Hypothesis(0), CongStep::Symmetry(0)],
        conclusion: LinExpr::var("y").sub(&LinExpr::var("x")),
    });
    assert!(check_proof(&goal, &cert, &LemmaTable::default()).is_ok());
}

#[test]
fn product_lower_bound_is_a_checked_cong_certificate() {
    let factors = vec![
        LinExpr::var("acc"),
        LinExpr::var("i").add(&LinExpr::constant(1)),
    ];
    let product = ProductGoal::new(factors, 1).expect("product goal");
    let goal = Goal::new("acc * (i + 1) >= 1")
        .assume(
            LinExpr::constant(1).sub(&LinExpr::var("acc")),
            "acc >= 1",
        )
        .with_range(
            "i",
            VarRange {
                lo: Some(0),
                hi: None,
                integer: true,
            },
        )
        .with_product(product);
    let ob = Obligation::new(goal, Tactic::Auto);
    let cert = accepted(&ob);
    assert_eq!(cert.kind(), "CongChain");
}

#[test]
fn product_certificate_tampering_is_rejected() {
    let product = ProductGoal::new(
        vec![
            LinExpr::var("acc"),
            LinExpr::var("i").add(&LinExpr::constant(1)),
        ],
        1,
    )
    .expect("product goal");
    let goal = Goal::new("acc * (i + 1) >= 1")
        .assume(
            LinExpr::constant(1).sub(&LinExpr::var("acc")),
            "acc >= 1",
        )
        .with_range(
            "i",
            VarRange {
                lo: Some(0),
                hi: None,
                integer: true,
            },
        )
        .with_product(product);
    let cert = accepted(&Obligation::new(goal.clone(), Tactic::Auto));
    let ProofCert::CongProduct(original) = cert else {
        panic!("product proof must use CongProduct");
    };

    let mut bad_bound = original.clone();
    bad_bound.bounds[0] = 0;
    assert!(check_proof(
        &goal,
        &ProofCert::CongProduct(bad_bound),
        &LemmaTable::default()
    )
    .is_err());

    let mut bad_factor = original.clone();
    bad_factor.factors[1] = LinExpr::var("i");
    assert!(check_proof(
        &goal,
        &ProofCert::CongProduct(bad_factor),
        &LemmaTable::default()
    )
    .is_err());

    let mut bad_factor_proof = original.clone();
    bad_factor_proof.proofs[0] = ProofCert::SepInterval(SepCert {
        pieces: vec![],
        total: None,
    });
    assert!(check_proof(
        &goal,
        &ProofCert::CongProduct(bad_factor_proof),
        &LemmaTable::default()
    )
    .is_err());

    let conflicting_goal = goal.with_conclusion(LinExpr::constant(1));
    assert!(check_proof(
        &conflicting_goal,
        &ProofCert::CongProduct(original),
        &LemmaTable::default()
    )
    .is_err());
}

#[test]
fn false_product_lower_bound_is_rejected() {
    let product = ProductGoal::new(
        vec![
            LinExpr::var("acc"),
            LinExpr::var("i").add(&LinExpr::constant(1)),
        ],
        1,
    )
    .expect("product goal");
    let goal = Goal::new("nonnegative factors need not have a positive product")
        .with_range(
            "acc",
            VarRange {
                lo: Some(0),
                hi: None,
                integer: true,
            },
        )
        .with_range(
            "i",
            VarRange {
                lo: Some(0),
                hi: None,
                integer: true,
            },
        )
        .with_product(product);
    match solve(&Obligation::new(goal, Tactic::Auto)) {
        SolveOutcome::Rejected(r) => assert_eq!(r.label(), "E2002/NONLINEAR"),
        SolveOutcome::Proved(_) => panic!("a zero factor must not prove a positive product"),
    }
}

#[test]
fn cost_certificate_soundness() {
    // declared: 512n + 512, inferred: 8n
    let declared = Cost {
        time: Poly::constant(512).mul(&Poly::var("n").add(&Poly::constant(1))),
        work: Poly::constant(512).mul(&Poly::var("n")),
        mem: Poly::constant(64),
    };
    let inferred = Cost {
        time: Poly::constant(8).mul(&Poly::var("n")),
        work: Poly::constant(8).mul(&Poly::var("n")),
        mem: Poly::constant(64),
    };
    let cert = CostCert::build("time", &declared.time, &inferred.time);
    assert!(cert.check().is_ok());
    let ob = Obligation {
        cost: Some(cert),
        ..Obligation::new(Goal::new("cost claim"), Tactic::Cost)
    };
    let proved = accepted(&ob);
    assert_eq!(proved.kind(), "CostMonotone");

    // An unsound claim must be rejected, never accepted vacuously.
    let bad = CostCert::build("time", &inferred.time, &declared.time);
    let ob = Obligation {
        cost: Some(bad),
        ..Obligation::new(Goal::new("bad cost claim"), Tactic::Cost)
    };
    assert!(matches!(solve(&ob), SolveOutcome::Rejected(_)));
}

#[test]
fn budgets_are_deterministic() {
    let goal = Goal::new("hard")
        .with_range(
            "a",
            VarRange {
                lo: Some(0),
                hi: Some(64),
                integer: true,
            },
        )
        .with_range(
            "b",
            VarRange {
                lo: Some(0),
                hi: Some(64),
                integer: true,
            },
        )
        .with_conclusion(
            LinExpr::var("a")
                .scale(3)
                .add(&LinExpr::var("b").scale(2))
                .sub(&LinExpr::constant(193)),
        );
    // Offsets are deterministic: identical inputs, identical verdicts.
    let run = || {
        let ob = Obligation::new(goal.clone(), Tactic::Lia).with_budget(40);
        let mut b = Budget::new(40);
        let _ = b.step();
        match solve(&ob) {
            SolveOutcome::Proved(_) => "proved".to_string(),
            SolveOutcome::Rejected(r) => r.label(),
        }
    };
    assert_eq!(run(), run());
}
