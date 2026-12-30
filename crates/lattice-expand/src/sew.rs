//! Thread captured values into region parameters (§5, SSMF block parameters).
//!
//! The lowering builds a region and keeps reading values that were defined
//! outside it: `if c { x + 1 }` lowers the arm into its own region but uses `x`
//! from the enclosing one. That is a fine AST shorthand and an invalid `Core`,
//! and every consumer says so — erasure resolves a value id to whatever region
//! last declared it (`use of undefined value` from the LLVM IR verifier) and the
//! VM binds a region's environment from its parameters.
//!
//! This pass makes the Core well formed *once*, after lowering:
//!
//!  * a region that uses a value it does not define captures it as a parameter
//!    with a **fresh** id, and its uses inside that region are rewritten to it;
//!  * every incoming edge passes the predecessor's id for the same value, so a
//!    predecessor that cannot supply it captures it in turn;
//!  * the fixpoint walks upwards along the dominator tree, which is finite.
//!
//! Ids have to be fresh because erasure and both backends key a single
//! environment by value id: two regions that both named their parameter `x4`
//! would collide. The convention is the one the lowering already uses for `if`
//! joins — the parameter is a fresh id, the edge passes the value.

use lattice_ast::core::{CoreFn, Op, RegionId, Terminator, ValueId};
use lattice_ast::surface::{Ident, Path, Type, TypeKind};
use lattice_ast::Span;
use std::collections::{BTreeMap, BTreeSet};

/// Make every region's parameter list complete. Returns whether anything changed.
pub fn thread_region_params(f: &mut CoreFn, known: &BTreeMap<ValueId, Type>) -> bool {
    // Parameters this pass created, and the value each one stands for.
    let mut origin_of: BTreeMap<ValueId, ValueId> = BTreeMap::new();
    let mut next = max_value(f) + 1;
    let mut types = value_types(f, known);
    let mut added_any = false;

    for _ in 0..256 {
        let defines = defines_map(f, &origin_of);
        let mut added = false;
        for i in 0..f.regions.len() {
            if f.regions[i].id == f.entry {
                continue;
            }
            // What this region needs: the values it reads, and whatever its
            // successors demand of it (their parameters' origins).
            let mut needed: BTreeSet<ValueId> = BTreeSet::new();
            for ins in &f.regions[i].instrs {
                for v in &ins.operands {
                    needed.insert(origin(&origin_of, *v));
                }
            }
            match &f.regions[i].term {
                // The arguments of an edge are evaluated here, in the region that
                // branches — a loop's back edge that passes a value defined in the
                // loop head (`for` re-passing the current accumulator) is exactly
                // this case, and leaving it out produced edges from a region that
                // could not see the value.
                Terminator::Br {
                    cond,
                    then_args,
                    else_args,
                    ..
                } => {
                    needed.insert(origin(&origin_of, *cond));
                    for v in then_args.iter().chain(else_args.iter()) {
                        needed.insert(origin(&origin_of, *v));
                    }
                }
                Terminator::Jmp { args, .. } => {
                    for v in args {
                        needed.insert(origin(&origin_of, *v));
                    }
                }
                Terminator::Ret(vs, _) | Terminator::Stop(vs) => {
                    needed.extend(vs.iter().map(|v| origin(&origin_of, *v)));
                }
                Terminator::Yield(vs, _, args) => {
                    needed.extend(vs.iter().map(|v| origin(&origin_of, *v)));
                    for v in args {
                        needed.insert(origin(&origin_of, *v));
                    }
                }
                // A segment cut is an ordinary edge to its resume region
                // (D-104): values it carries must be threaded like jump
                // arguments, or a cut inside a loop references values the
                // loop body never had.
                Terminator::Suspend(_, args) => {
                    for v in args {
                        needed.insert(origin(&origin_of, *v));
                    }
                }
                _ => {}
            }
            for target in successors(&f.regions[i].term) {
                if target == f.regions[i].id {
                    continue;
                }
                // The successor's *own* parameters are supplied by the arguments
                // this region already passes; only the captures added below need
                // a value from here.
                if let Some(tr) = f.regions.iter().find(|r| r.id == target) {
                    for (q, _) in &tr.params {
                        if let Some(o) = origin_of.get(q) {
                            needed.insert(*o);
                        }
                    }
                }
            }
            let have: BTreeSet<ValueId> =
                defines.get(&f.regions[i].id).cloned().unwrap_or_default();
            let mut missing: Vec<ValueId> = needed.difference(&have).copied().collect();
            missing.sort();
            for o in missing {
                let p = next;
                next += 1;
                origin_of.insert(p, o);
                let ty = types
                    .get(&o)
                    .cloned()
                    .unwrap_or_else(|| Type::unit(Span::dummy()));
                f.regions[i].params.push((p, ty.clone()));
                types.insert(p, ty);
                rename_uses(&mut f.regions[i], &origin_of, o, p);
                added = true;
            }
        }
        if !added {
            break;
        }
        added_any = true;
    }
    wire_edges(f, &origin_of);
    added_any
}

fn max_value(f: &CoreFn) -> ValueId {
    let mut max = 0;
    let mut bump = |v: ValueId| max = max.max(v + 1);
    for r in &f.regions {
        for (v, _) in &r.params {
            bump(*v);
        }
        for ins in &r.instrs {
            if let Some(v) = ins.result {
                bump(v);
            }
            for v in &ins.operands {
                bump(*v);
            }
        }
        match &r.term {
            Terminator::Br {
                cond,
                then_args,
                else_args,
                ..
            } => {
                bump(*cond);
                for v in then_args.iter().chain(else_args.iter()) {
                    bump(*v);
                }
            }
            Terminator::Jmp { args, .. } => {
                for v in args {
                    bump(*v);
                }
            }
            Terminator::Ret(vs, _) | Terminator::Stop(vs) => {
                for v in vs {
                    bump(*v);
                }
            }
            Terminator::Yield(vs, _, args) => {
                for v in vs.iter().chain(args.iter()) {
                    bump(*v);
                }
            }
            Terminator::Suspend(_, args) => {
                for v in args {
                    bump(*v);
                }
            }
            _ => {}
        }
    }
    max
}

fn origin(origin_of: &BTreeMap<ValueId, ValueId>, v: ValueId) -> ValueId {
    *origin_of.get(&v).unwrap_or(&v)
}

/// Per region: which origins it already holds (as parameters or definitions).
fn defines_map(
    f: &CoreFn,
    origin_of: &BTreeMap<ValueId, ValueId>,
) -> BTreeMap<RegionId, BTreeSet<ValueId>> {
    local_ids(f, origin_of)
        .into_iter()
        .map(|(id, m)| (id, m.keys().copied().collect()))
        .collect()
}

/// Per region: origin value → the id that stands for it *in that region*.
fn local_ids(
    f: &CoreFn,
    origin_of: &BTreeMap<ValueId, ValueId>,
) -> BTreeMap<RegionId, BTreeMap<ValueId, ValueId>> {
    let mut out: BTreeMap<RegionId, BTreeMap<ValueId, ValueId>> = BTreeMap::new();
    for r in &f.regions {
        let map = out.entry(r.id).or_default();
        for (p, _) in &r.params {
            map.insert(origin(origin_of, *p), *p);
        }
        for ins in &r.instrs {
            if let Some(v) = ins.result {
                map.insert(origin(origin_of, v), v);
            }
        }
    }
    out
}

fn successors(term: &Terminator) -> Vec<RegionId> {
    match term {
        Terminator::Br {
            then_region,
            else_region,
            ..
        } => vec![*then_region, *else_region],
        Terminator::Jmp { target, .. } => vec![*target],
        Terminator::Suspend(target, _) => vec![*target],
        Terminator::Yield(_, target, _) => vec![*target],
        _ => Vec::new(),
    }
}

/// Replace every use of `from` in `region` with `to`.
fn rename_uses(
    region: &mut lattice_ast::core::CoreRegion,
    origin_of: &BTreeMap<ValueId, ValueId>,
    from: ValueId,
    to: ValueId,
) {
    let swap = |v: &mut ValueId| {
        if origin(origin_of, *v) == from {
            *v = to;
        }
    };
    for ins in region.instrs.iter_mut() {
        for o in ins.operands.iter_mut() {
            swap(o);
        }
    }
    match &mut region.term {
        Terminator::Br {
            cond,
            then_args,
            else_args,
            ..
        } => {
            swap(cond);
            for v in then_args.iter_mut().chain(else_args.iter_mut()) {
                swap(v);
            }
        }
        Terminator::Jmp { args, .. } => {
            for v in args.iter_mut() {
                swap(v);
            }
        }
        Terminator::Ret(vs, _) | Terminator::Stop(vs) => {
            for v in vs.iter_mut() {
                swap(v);
            }
        }
        Terminator::Yield(vs, _, args) => {
            for v in vs.iter_mut().chain(args.iter_mut()) {
                swap(v);
            }
        }
        Terminator::Suspend(_, args) => {
            for v in args.iter_mut() {
                swap(v);
            }
        }
        _ => {}
    }
}

/// Wire every edge: keep the arguments the lowering already passes (they say
/// which value each original parameter receives) and append one argument per
/// captured parameter, taken from the predecessor's own id for that value.
fn wire_edges(f: &mut CoreFn, origin_of: &BTreeMap<ValueId, ValueId>) {
    let local = local_ids(f, origin_of);
    let params: BTreeMap<RegionId, Vec<ValueId>> = f
        .regions
        .iter()
        .map(|r| (r.id, r.params.iter().map(|(v, _)| *v).collect()))
        .collect();
    for i in 0..f.regions.len() {
        let here = local.get(&f.regions[i].id).cloned().unwrap_or_default();
        // The value lives here if this region defines it or captured it;
        // otherwise it is a function parameter, and the free id is what an edge
        // must pass (exactly what the lowering does for `main`'s arguments).
        let resolve = |q: &ValueId| -> Option<ValueId> {
            let o = origin(origin_of, *q);
            Some(here.get(&o).copied().unwrap_or(o))
        };
        let params = params.clone();
        let build = |target: &RegionId, old: &[ValueId]| -> Vec<ValueId> {
            let mut args = Vec::new();
            if let Some(ps) = params.get(target) {
                for (k, q) in ps.iter().enumerate() {
                    if let Some(o) = origin_of.get(q) {
                        // A parameter this pass created: the predecessor must
                        // hold the value it stands for.
                        if let Some(v) = resolve(o) {
                            args.push(v);
                        }
                    } else if let Some(v) = old.get(k) {
                        args.push(*v);
                    }
                }
            }
            args
        };
        match &mut f.regions[i].term {
            Terminator::Br {
                then_region,
                then_args,
                else_region,
                else_args,
                ..
            } => {
                let (t, e) = (*then_region, *else_region);
                let (ta, ea) = (then_args.clone(), else_args.clone());
                *then_args = build(&t, &ta);
                *else_args = build(&e, &ea);
            }
            Terminator::Jmp { target, args } => {
                let t = *target;
                let old = args.clone();
                *args = build(&t, &old);
            }
            Terminator::Suspend(target, args) => {
                let t = *target;
                let old = args.clone();
                *args = build(&t, &old);
            }
            Terminator::Yield(_, target, args) => {
                let t = *target;
                let old = args.clone();
                *args = build(&t, &old);
            }
            _ => {}
        }
    }
}

/// Types of the values in the function: what the lowering recorded, plus what
/// the ops imply. `Arith { ty }` and friends type their operands as well as
/// their result — that is what lets a *parameter* captured from an outer region
/// keep its type instead of being erased as a ghost.
fn value_types(f: &CoreFn, known: &BTreeMap<ValueId, Type>) -> BTreeMap<ValueId, Type> {
    let mut types = known.clone();
    for r in &f.regions {
        for (v, t) in &r.params {
            types.entry(*v).or_insert_with(|| t.clone());
        }
    }
    for _ in 0..4 {
        let mut grew = false;
        for r in &f.regions {
            for ins in &r.instrs {
                let op_ty = op_type(&ins.op);
                if let (Some(v), Some(t)) = (ins.result, op_ty.clone()) {
                    if let std::collections::btree_map::Entry::Vacant(e) = types.entry(v) {
                        e.insert(t);
                        grew = true;
                    }
                }
                // Operands of a typed op share its type; a comparison takes the
                // type of whichever operand is already known.
                //
                // Filling only *unknown* types matters: a known type is what the
                // lowering recorded, and overwriting it from an operation is how
                // a `u32` parameter became a `u64` region parameter — the
                // mismatch clang then rejected (D-17).
                let share = match &ins.op {
                    Op::Cmp(_) => ins.operands.iter().find_map(|v| types.get(v).cloned()),
                    // A cast's operand does not have the result's type.
                    Op::Cast { .. } => None,
                    _ => op_ty.clone(),
                };
                if let Some(t) = share {
                    for v in &ins.operands {
                        if !types.contains_key(v) {
                            types.insert(*v, t.clone());
                            grew = true;
                        }
                    }
                }
            }
        }
        if !grew {
            break;
        }
    }
    types
}

fn path(name: &str, span: Span) -> Type {
    Type::new(
        TypeKind::Path {
            path: Path::single(Ident::new(name, span)),
            args: Vec::new(),
        },
        span,
    )
}

fn op_type(op: &Op) -> Option<Type> {
    let span = Span::dummy();
    match op {
        Op::Arith { ty, .. }
        | Op::Div { ty }
        | Op::Mod { ty }
        | Op::Neg { ty }
        | Op::Mid { ty }
        | Op::Min { ty }
        | Op::Max { ty }
        | Op::Bit(_, ty)
        | Op::Cnt(_, ty) => Some(path(ty.name(), span)),
        Op::FArith { ty, .. }
        | Op::FNeg(ty)
        | Op::FAbs(ty)
        | Op::FSqrt(ty)
        | Op::FMin(ty)
        | Op::FMax(ty)
        | Op::FFloor(ty)
        | Op::FCeil(ty)
        | Op::FTrunc(ty)
        | Op::FFma(ty) => Some(path(ty.name(), span)),
        Op::Cmp(_) | Op::Not | Op::FCmp { .. } | Op::IsNan(_) | Op::IsFinite(_) => {
            Some(path("bool", span))
        }
        Op::Cast { to, .. } => Some(path(to, span)),
        Op::Read { ty } | Op::PtrLoad { ty } | Op::VolatileLoad { ty } => Some(path(ty, span)),
        _ => None,
    }
}
