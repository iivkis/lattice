//! Compile-time specialisation of erased LIR.
//!
//! The first entry here is `S1` from `docs/design/SPECIALISATION.md`: a literal that
//! only ever feeds a binary operation becomes part of that operation
//! (`LirInstr::BinK`), instead of being materialised in a slot by a `Const` that
//! the interpreter then dispatches, writes and reads.
//!
//! Why this is a compiler pass and not a VM trick: the answer must be the same
//! in both executors, and the only thing both executors share is the erased
//! program (`erase(core) == lir`, §11.4). A plan that lives inside the
//! interpreter would make the VM run a slightly different program from the one
//! the emitter lowers, which is exactly the class of divergence D-82 forbids.
//! Everything here is a rewrite of the same program into a shorter spelling of
//! it: the values, the types, the results and the edges do not change.
//!
//! The pass is deliberately local and conservative:
//!
//! * only a literal whose *every* read is the right operand of a `Bin` folds —
//!   a constant that a call, an aggregate, an edge or a comparison of two
//!   constants consumes keeps its slot;
//! * only scalar literals fold (`Int`, `Float`, `Bool`, `Char`); text, bytes,
//!   hashes and symbols are views on arena bytes, and moving them would move an
//!   allocation, which is not what this pass is about;
//! * the left operand is not folded yet. `1u64 + x` keeps its `Const`, because
//!   swapping the operands of an operation the erasure did not call commutative
//!   would be a semantic change dressed as an optimisation.

use lattice_ast::core::LitVal;

use crate::lir::{LirInstr, LirTerm, LirTy, LirValue};

/// Fold `Const` + `Bin` pairs in one region.
///
/// `results` is index-aligned with `instrs` (`LirRegion::results`), so a dropped
/// instruction takes its result entry with it: the pairing is what the
/// validator and the VM read the region through, and a pass that renumbers one
/// without the other is a silent miscompile.
pub fn fold_literals(
    instrs: Vec<LirInstr>,
    results: Vec<Option<LirValue>>,
    term: &LirTerm,
) -> (Vec<LirInstr>, Vec<Option<LirValue>>) {
    assert_eq!(
        instrs.len(),
        results.len(),
        "results is index-aligned with instrs"
    );

    // The literal a candidate `Const` defines, by the value it defines.
    let mut candidate: std::collections::BTreeMap<LirValue, (LitVal, LirTy)> =
        std::collections::BTreeMap::new();
    for (i, ins) in instrs.iter().enumerate() {
        if let LirInstr::Const(lit, ty) = ins {
            if !folds(lit) {
                continue;
            }
            if let Some(Some(value)) = results.get(i) {
                candidate.insert(*value, (lit.clone(), ty.clone()));
            }
        }
    }
    if candidate.is_empty() {
        return (instrs, results);
    }

    // A candidate folds only if every read of it is the right operand of a
    // `Bin`. Anything else — a call argument, an aggregate field, a terminator
    // argument, being the left operand — keeps the value in its slot.
    let mut folds_ok: std::collections::BTreeMap<LirValue, bool> =
        candidate.keys().map(|v| (*v, true)).collect();
    let mut reads: std::collections::BTreeMap<LirValue, usize> =
        candidate.keys().map(|v| (*v, 0usize)).collect();
    let mut seen = Vec::new();
    for ins in &instrs {
        seen.clear();
        ins.reads_into(&mut seen);
        for value in seen.iter().copied() {
            if !candidate.contains_key(&value) {
                continue;
            }
            *reads.get_mut(&value).expect("counted") += 1;
            let right_operand = matches!(
                ins,
                LirInstr::Bin { rhs, lhs, .. } if *rhs == value && *lhs != value
            );
            if !right_operand {
                folds_ok.insert(value, false);
            }
        }
    }
    for value in term_reads(term) {
        if candidate.contains_key(&value) {
            folds_ok.insert(value, false);
        }
    }

    // A constant nobody reads is not this pass's business (dead code is a
    // different rewrite with a different justification); it stays.
    let folding: std::collections::BTreeMap<LirValue, (LitVal, LirTy)> = candidate
        .into_iter()
        .filter(|(value, _)| {
            folds_ok.get(value).copied().unwrap_or(false)
                && reads.get(value).copied().unwrap_or(0) > 0
        })
        .collect();
    if folding.is_empty() {
        return (instrs, results);
    }

    let mut out_instrs = Vec::with_capacity(instrs.len());
    let mut out_results = Vec::with_capacity(results.len());
    for (i, ins) in instrs.into_iter().enumerate() {
        // The `Const` that only fed a `Bin` disappears: the literal now travels
        // inside the instruction that consumes it.
        if let Some(Some(value)) = results.get(i) {
            if folding.contains_key(value) {
                continue;
            }
        }
        let ins = match ins {
            LirInstr::Bin { op, lhs, rhs, ty } if folding.contains_key(&rhs) => {
                let (k, lit_ty) = folding[&rhs].clone();
                LirInstr::BinK {
                    op,
                    lhs,
                    k,
                    lit_ty,
                    ty,
                }
            }
            other => other,
        };
        out_instrs.push(ins);
        out_results.push(results[i]);
    }
    (out_instrs, out_results)
}

/// A literal that is pure data: no address, no arena bytes, nothing to own.
fn folds(lit: &LitVal) -> bool {
    matches!(
        lit,
        LitVal::Int(_) | LitVal::Float(_) | LitVal::Bool(_) | LitVal::Char(_)
    )
}

/// Every value a terminator reads.
fn term_reads(term: &LirTerm) -> Vec<LirValue> {
    let mut out = Vec::new();
    match term {
        LirTerm::Br {
            cond,
            then_args,
            else_args,
            ..
        } => {
            out.push(*cond);
            out.extend(then_args.iter().copied());
            out.extend(else_args.iter().copied());
        }
        LirTerm::Jmp { args, .. } | LirTerm::Suspend { args, .. } => {
            out.extend(args.iter().copied())
        }
        LirTerm::Yield { values, args, .. } => {
            out.extend(values.iter().copied());
            out.extend(args.iter().copied());
        }
        LirTerm::Ret(values, writebacks) => {
            out.extend(values.iter().copied());
            out.extend(writebacks.iter().map(|(_, value)| *value));
        }
        LirTerm::PollPending(_) | LirTerm::Unreachable => {}
    }
    out
}

/// Inline a region whose whole body is one pure instruction into each of its
/// predecessors, so the edge into it stops being an edge (`S2` in
/// `docs/design/SPECIALISATION.md`).
///
/// The shape this targets is the one every `while` loop erases to: a header
/// region whose only instruction is the comparison and whose terminator is the
/// branch, entered from the entry region and from the loop body. Nothing in the
/// header needs a region of its own — no state, no other instructions, no side
/// effects — yet the interpreter pays a full entry for it on every iteration.
/// Measured before the pass: `arith` pays **4 000 003 entries** for 2 000 000
/// iterations and `structure` **1 400 003** for 700 000, two per iteration, and
/// one of the two is this header.
///
/// Deliberately narrow, because every widening is a new way to be wrong:
///
/// * only regions with exactly one instruction, and only a pure one (`Bin`,
///   `BinK`, `Un`, `Cast`, `Const`, `Copy`) — nothing that allocates, writes,
///   calls or zeroizes;
/// * only when **every** predecessor arrives by `Jmp`. A predecessor that
///   arrives through one arm of a `Br` cannot absorb a second branch, so such a
///   header keeps its region;
/// * not the entry region, not inside a `poll` (its regions are states, not
///   blocks), not a region with a self-edge, and not a region one of whose
///   predecessors is itself a candidate (chains are left to the next round,
///   which recomputes the edges rather than trusting a stale list).
///
/// The rewrite is a renaming, not a re-decision: the instruction's result gets a
/// fresh id in each predecessor (ids are unique across a function and two
/// predecessors may not define the same value), every parameter of the inlined
/// region is replaced by the argument its predecessor passed, and the
/// predecessor inherits the inlined terminator. The answer cannot change
/// because the program is not re-associated: the same instruction runs on the
/// same operands, one edge earlier.
pub fn inline_single_instruction_regions(f: &mut crate::lir::LirFn) {
    use crate::lir::LirTerm;
    use std::collections::{BTreeMap, BTreeSet};

    if f.is_poll {
        return;
    }
    let mut next = next_value(f);
    loop {
        // Recomputed every round: a round can turn a predecessor into a
        // two-instruction region, or make a chain's second link inlinable.
        let entry = f.entry;
        let mut self_edge: BTreeSet<u32> = BTreeSet::new();
        for region in &f.regions {
            if term_targets(&region.term).contains(&region.id) {
                self_edge.insert(region.id);
            }
        }
        let empty = BTreeMap::new();
        let candidate = |r: &crate::lir::LirRegion| {
            r.id != entry
                && r.instrs.len() == 1
                && !self_edge.contains(&r.id)
                && inlined(&r.instrs[0], &empty).is_some()
        };
        let candidates: BTreeSet<u32> = f
            .regions
            .iter()
            .filter(|r| candidate(r))
            .map(|r| r.id)
            .collect();
        let mut inlined_one = false;
        for id in candidates.iter().copied() {
            let preds: Vec<usize> = f
                .regions
                .iter()
                .enumerate()
                .filter(|(_, r)| r.id != id && term_targets(&r.term).contains(&id))
                .map(|(i, _)| i)
                .collect();
            let ready = !preds.is_empty()
                && preds.iter().all(|&i| {
                    matches!(f.regions[i].term, LirTerm::Jmp { .. })
                        && !candidates.contains(&f.regions[i].id)
                });
            if !ready {
                continue;
            }
            let Some(home) = f.regions.iter().position(|r| r.id == id) else {
                continue;
            };
            let header = f.regions[home].clone();
            for &p in &preds {
                let LirTerm::Jmp { args, .. } = &f.regions[p].term else {
                    continue;
                };
                let args = args.clone();
                let mut map: BTreeMap<u32, u32> = header
                    .params
                    .iter()
                    .map(|(param, _)| *param)
                    .zip(args)
                    .collect();
                let Some(body) = inlined(&header.instrs[0], &map) else {
                    continue;
                };
                let fresh = next;
                next += 1;
                let region = &mut f.regions[p];
                region.instrs.push(body);
                region.results.push(Some(fresh));
                if let Some(defined) = header.results.first().copied().flatten() {
                    map.insert(defined, fresh);
                }
                region.term = subst_term(&header.term, &map);
                inlined_one = true;
            }
            f.regions.retain(|r| r.id != id);
        }
        if !inlined_one {
            break;
        }
    }
}

/// The instruction kinds that may be moved one edge earlier: pure, total (they
/// cannot leave a slot unbound) and owning nothing.
fn inlined(
    ins: &LirInstr,
    map: &std::collections::BTreeMap<LirValue, LirValue>,
) -> Option<LirInstr> {
    let s = |v: LirValue| *map.get(&v).unwrap_or(&v);
    Some(match ins {
        LirInstr::Bin { op, lhs, rhs, ty } => LirInstr::Bin {
            op: op.clone(),
            lhs: s(*lhs),
            rhs: s(*rhs),
            ty: ty.clone(),
        },
        LirInstr::BinK {
            op,
            lhs,
            k,
            lit_ty,
            ty,
        } => LirInstr::BinK {
            op: op.clone(),
            lhs: s(*lhs),
            k: k.clone(),
            lit_ty: lit_ty.clone(),
            ty: ty.clone(),
        },
        LirInstr::Un { op, operand, ty } => LirInstr::Un {
            op: op.clone(),
            operand: s(*operand),
            ty: ty.clone(),
        },
        LirInstr::Cast { from, to, value } => LirInstr::Cast {
            from: from.clone(),
            to: to.clone(),
            value: s(*value),
        },
        LirInstr::Const(lit, ty) => LirInstr::Const(lit.clone(), ty.clone()),
        LirInstr::Copy(value) => LirInstr::Copy(s(*value)),
        _ => return None,
    })
}

/// The region ids a terminator can jump to.
fn term_targets(term: &LirTerm) -> Vec<u32> {
    match term {
        LirTerm::Br {
            then_region,
            else_region,
            ..
        } => vec![*then_region, *else_region],
        LirTerm::Jmp { target, .. }
        | LirTerm::Suspend { target, .. }
        | LirTerm::Yield { target, .. } => vec![*target],
        LirTerm::Ret(..) | LirTerm::PollPending(_) | LirTerm::Unreachable => Vec::new(),
    }
}

fn subst_term(term: &LirTerm, map: &std::collections::BTreeMap<LirValue, LirValue>) -> LirTerm {
    let s = |v: &LirValue| *map.get(v).unwrap_or(v);
    match term {
        LirTerm::Br {
            cond,
            then_args,
            then_region,
            else_args,
            else_region,
        } => LirTerm::Br {
            cond: s(cond),
            then_args: then_args.iter().map(s).collect(),
            then_region: *then_region,
            else_args: else_args.iter().map(s).collect(),
            else_region: *else_region,
        },
        LirTerm::Jmp { target, args } => LirTerm::Jmp {
            target: *target,
            args: args.iter().map(s).collect(),
        },
        LirTerm::Ret(values, writebacks) => LirTerm::Ret(
            values.iter().map(s).collect(),
            writebacks.iter().map(|(slot, v)| (*slot, s(v))).collect(),
        ),
        LirTerm::Yield {
            values,
            target,
            args,
        } => LirTerm::Yield {
            values: values.iter().map(s).collect(),
            target: *target,
            args: args.iter().map(s).collect(),
        },
        other => other.clone(),
    }
}

/// One past every value id the function mentions.
fn next_value(f: &crate::lir::LirFn) -> u32 {
    let mut top = 0u32;
    let mut bump = |v: u32| top = top.max(v.saturating_add(1));
    for (v, _) in &f.params {
        bump(*v);
    }
    for region in &f.regions {
        for (v, _) in &region.params {
            bump(*v);
        }
        for v in region.results.iter().copied().flatten() {
            bump(v);
        }
        for ins in &region.instrs {
            let mut reads = Vec::new();
            ins.reads_into(&mut reads);
            for v in reads {
                bump(v);
            }
        }
        for v in term_reads(&region.term) {
            bump(v);
        }
        if let LirTerm::Ret(_, writebacks) = &region.term {
            for (_, v) in writebacks {
                bump(*v);
            }
        }
    }
    top
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lir::{LirFn, LirRegion};
    use lattice_ast::Hash;

    fn ty() -> LirTy {
        LirTy::int(64, false)
    }

    fn region(
        id: u32,
        params: Vec<(LirValue, LirTy)>,
        instrs: Vec<LirInstr>,
        results: Vec<Option<LirValue>>,
        term: LirTerm,
    ) -> LirRegion {
        LirRegion {
            id,
            label: format!("R{id}"),
            params,
            instrs,
            results,
            term,
        }
    }

    fn function(regions: Vec<LirRegion>, entry: u32) -> LirFn {
        let mut f = LirFn {
            name: "main".into(),
            core_hash: Hash::zero(),
            hash: Hash::zero(),
            params: Vec::new(),
            rets: vec![ty()],
            entry,
            regions,
            is_poll: false,
            state_slots: Vec::new(),
            calls: Vec::new(),
        };
        f.compute_hash();
        f
    }

    /// `1 + 1` is spelled `Const` + `Bin` until the pass runs, and one
    /// instruction after it: the answer cannot change because the literal is
    /// still the same literal, in the same operation, with the same type.
    #[test]
    fn a_literal_that_only_feeds_a_binary_operation_folds_into_it() {
        let f = function(
            vec![region(
                0,
                vec![(0, ty())],
                vec![
                    LirInstr::Const(LitVal::Int(1), ty()),
                    LirInstr::Bin {
                        op: "addTrap".into(),
                        lhs: 0,
                        rhs: 1,
                        ty: ty(),
                    },
                ],
                vec![Some(1), Some(2)],
                LirTerm::Ret(vec![2], Vec::new()),
            )],
            0,
        );
        let r = &f.regions[0];
        let (instrs, results) = fold_literals(r.instrs.clone(), r.results.clone(), &r.term);
        assert_eq!(instrs.len(), 1, "the Const is gone");
        assert_eq!(results, vec![Some(2)], "and so is its result entry");
        match &instrs[0] {
            LirInstr::BinK {
                op, lhs, k, lit_ty, ..
            } => {
                assert_eq!(op, "addTrap");
                assert_eq!(*lhs, 0);
                assert_eq!(k, &LitVal::Int(1));
                assert_eq!(lit_ty, &ty());
            }
            other => panic!("expected the folded operation, got {other:?}"),
        }
    }

    /// A literal the terminator passes along is not free data: the edge reads a
    /// slot, so the `Const` keeps it.
    #[test]
    fn a_literal_the_terminator_reads_keeps_its_slot() {
        let f = function(
            vec![
                region(
                    0,
                    vec![(0, ty())],
                    vec![LirInstr::Const(LitVal::Int(1), ty())],
                    vec![Some(1)],
                    LirTerm::Jmp {
                        target: 1,
                        args: vec![1],
                    },
                ),
                region(
                    1,
                    vec![(2, ty())],
                    vec![],
                    vec![],
                    LirTerm::Ret(vec![2], Vec::new()),
                ),
            ],
            0,
        );
        let r = &f.regions[0];
        let (instrs, _) = fold_literals(r.instrs.clone(), r.results.clone(), &r.term);
        assert_eq!(instrs.len(), 1, "an edge argument is a read");
    }

    /// The loop header every `while` erases to: one comparison, a branch, and
    /// two `Jmp` predecessors. After the pass there is no header left, the
    /// predecessors own the comparison, and the branch reads its fresh result.
    #[test]
    fn a_one_instruction_loop_header_is_inlined_into_its_predecessors() {
        let f = {
            let mut f = function(
                vec![
                    region(
                        0,
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                        LirTerm::Jmp {
                            target: 1,
                            args: vec![7],
                        },
                    ),
                    region(
                        1,
                        vec![(10, ty())],
                        vec![
                            LirInstr::Bin {
                                op: "cmp:Lt".into(),
                                lhs: 10,
                                rhs: 11,
                                ty: LirTy::Bool,
                            },
                            LirInstr::Bin {
                                op: "addTrap".into(),
                                lhs: 10,
                                rhs: 10,
                                ty: ty(),
                            },
                        ],
                        vec![Some(12), Some(13)],
                        LirTerm::Jmp {
                            target: 1,
                            args: vec![13],
                        },
                    ),
                ],
                0,
            );
            f.regions[0]
                .instrs
                .push(LirInstr::Const(LitVal::Int(0), ty()));
            f.regions[0].results.push(Some(7));
            // R2 is the header: one comparison, then the branch.
            f.regions.push(region(
                2,
                vec![(20, ty())],
                vec![LirInstr::Bin {
                    op: "cmp:Lt".into(),
                    lhs: 20,
                    rhs: 7,
                    ty: LirTy::Bool,
                }],
                vec![Some(21)],
                LirTerm::Br {
                    cond: 21,
                    then_args: vec![20],
                    then_region: 1,
                    else_args: Vec::new(),
                    else_region: 3,
                },
            ));
            f.regions.push(region(
                3,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                LirTerm::Ret(vec![10], Vec::new()),
            ));
            // R0 jumps to the header and the body jumps back to it.
            f.regions[0].term = LirTerm::Jmp {
                target: 2,
                args: vec![7],
            };
            f.regions[1].term = LirTerm::Jmp {
                target: 2,
                args: vec![13],
            };
            f
        };
        let mut f = f;
        inline_single_instruction_regions(&mut f);
        assert!(
            !f.regions.iter().any(|r| r.id == 2),
            "the header is not a region any more"
        );
        for id in [0u32, 1] {
            let r = f.regions.iter().find(|r| r.id == id).expect("region");
            assert!(
                matches!(r.term, LirTerm::Br { .. }),
                "R{id} inherited the header's branch"
            );
            assert!(
                r.instrs
                    .iter()
                    .any(|i| matches!(i, LirInstr::Bin { op, .. } if op == "cmp:Lt")),
                "R{id} owns the comparison now"
            );
            let last = r
                .results
                .iter()
                .copied()
                .flatten()
                .last()
                .expect("a result");
            let LirTerm::Br { cond, .. } = &r.term else {
                unreachable!()
            };
            assert_eq!(*cond, last, "the branch reads the fresh id");
        }
    }

    /// Not every one-instruction region is a header: one entered through an arm
    /// of a `Br` cannot absorb a second branch, so it stays.
    #[test]
    fn a_region_entered_by_a_branch_arm_is_left_alone() {
        let mut f = function(
            vec![
                region(
                    0,
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                    LirTerm::Br {
                        cond: 0,
                        then_args: Vec::new(),
                        then_region: 1,
                        else_args: Vec::new(),
                        else_region: 2,
                    },
                ),
                region(
                    1,
                    Vec::new(),
                    vec![LirInstr::Const(LitVal::Int(1), ty())],
                    vec![Some(5)],
                    LirTerm::Ret(vec![5], Vec::new()),
                ),
                region(2, Vec::new(), Vec::new(), Vec::new(), LirTerm::Unreachable),
            ],
            0,
        );
        inline_single_instruction_regions(&mut f);
        assert!(f.regions.iter().any(|r| r.id == 1), "R1 is still a region");
    }
}
