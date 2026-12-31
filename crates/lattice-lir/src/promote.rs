//! Stack promotion and its budget (SPEC §11.1).
//!
//! An `Arr` whose whole storage is at most 4096 bytes becomes a frame slot
//! (`alloca`, 64-byte aligned). Anything larger, and anything with an unknown
//! length, stays on the heap: promotion is an optimisation, never a proof, so it
//! fails towards the heap.

use crate::lir::{LirFn, LirInstr, LirTerm, LirTy, LirValue};
use crate::{ALLOC_ALIGN, STACK_PROMOTION_LIMIT};
use std::collections::BTreeSet;

/// The request erasure makes for one allocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PromotePlan {
    pub elem_size: u32,
    pub count: u32,
}

impl PromotePlan {
    pub fn bytes(&self) -> u32 {
        self.elem_size.saturating_mul(self.count)
    }
}

/// Where an allocation goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FramePlan {
    Stack,
    Heap,
}

impl FramePlan {
    /// The LIR instruction this plan denotes for a one-element allocation.
    /// Use `instr_count` when the allocation has an explicit element count.
    pub fn instr(self, ty: LirTy) -> LirInstr {
        self.instr_count(ty, 1)
    }

    /// The LIR instruction this plan denotes. A stack slot describes the whole
    /// array as `Arr[T, count]`; a heap allocation keeps `count` on `Alloc`.
    /// Dropping the count here used to allocate one element for `par_map` and
    /// for every other fixed-size array.
    pub fn instr_count(self, ty: LirTy, count: u32) -> LirInstr {
        match self {
            FramePlan::Stack => LirInstr::Alloca {
                ty: LirTy::Arr {
                    elem: Box::new(ty),
                    len: count,
                },
                align: ALLOC_ALIGN,
            },
            FramePlan::Heap => LirInstr::Alloc { ty, count },
        }
    }
}

/// Decide where an allocation lives.
pub fn plan_frame(plan: &PromotePlan) -> FramePlan {
    if plan.count == 0 {
        return FramePlan::Heap;
    }
    if plan.bytes() <= STACK_PROMOTION_LIMIT {
        FramePlan::Stack
    } else {
        FramePlan::Heap
    }
}

/// Return the allocation results whose pointer may escape the function.
///
/// This is deliberately conservative. Local `Load`/`Store`/`Len` uses do not
/// expose the allocation, but a return, call, copy, update, cast, aggregate
/// construction, runtime call, or region edge does. In particular, a returned
/// fixed array must never be promoted to a callee-local `alloca`.
fn escaping_allocations(f: &LirFn) -> BTreeSet<LirValue> {
    let mut candidates = BTreeSet::new();
    for region in &f.regions {
        for (index, ins) in region.instrs.iter().enumerate() {
            if matches!(ins, LirInstr::Alloc { .. }) {
                if let Some(value) = region.result_of(index) {
                    candidates.insert(value);
                }
            }
        }
    }

    let mut escaping = BTreeSet::new();
    let mut mark = |value: LirValue| {
        if candidates.contains(&value) {
            escaping.insert(value);
        }
    };
    for region in &f.regions {
        for ins in &region.instrs {
            match ins {
                // These operations only access the allocation's memory. The
                // index is a scalar in well-typed LIR; the pointer itself is
                // not returned or retained by the operation.
                LirInstr::Alloc { .. }
                | LirInstr::Alloca { .. }
                | LirInstr::Load { .. }
                | LirInstr::Zeroize(_)
                | LirInstr::FoldBegin { .. }
                | LirInstr::FoldNext { .. }
                | LirInstr::ParJoin { .. }
                | LirInstr::FnAddr { .. }
                | LirInstr::Const(..) => {}
                // Native length queries read the allocation header. Promoting
                // this block to an `alloca` would make `lat_alloc_len` inspect
                // unrelated stack bytes, so keep length-observed blocks on the heap.
                LirInstr::Len(value) => mark(*value),
                LirInstr::Store { value, .. } => mark(*value),
                // An update returns the same pointer as its result. Treat the
                // pointer as escaping even when a later use is not obvious.
                LirInstr::Update { ptr, value, .. } => {
                    mark(*ptr);
                    mark(*value);
                }
                LirInstr::Copy(value) | LirInstr::Free(value) => mark(*value),
                // A copy reads the source's bytes and returns fresh storage, so
                // the source keeps its identity (it is not promoted to the stack).
                LirInstr::CopyArr { src, .. } => mark(*src),
                // A slice value holds the address of its first element, so the
                // base keeps its identity for as long as the slice can be used.
                LirInstr::MakeSlice { base, .. } | LirInstr::SliceAt { base, .. } => mark(*base),
                // A view's address is derived from the base, so the base must
                // keep its identity (no stack promotion of the viewed object).
                LirInstr::Offset { base, index, .. } => {
                    mark(*base);
                    mark(*index);
                }
                LirInstr::Cast { value, .. } | LirInstr::Field { base: value, .. } => mark(*value),
                // A field store keeps the base's identity as its result, so the
                // base is treated exactly like an aggregate update's pointer.
                LirInstr::FieldStore { base, value, .. } => {
                    mark(*base);
                    mark(*value);
                }
                LirInstr::Construct { args, .. }
                | LirInstr::ValuedParJoin { args, .. }
                | LirInstr::Reduce { args, .. }
                // Arguments cross into C: the callee may retain any pointer
                // it is handed, so every operand escapes like a call's.
                | LirInstr::FfiCall { args, .. }
                | LirInstr::Runtime { args, .. } => {
                    for value in args {
                        mark(*value);
                    }
                }
                // An indirect call hands its arguments to a callee the compiler
                // cannot see, so they escape exactly like a direct call's.
                LirInstr::CallValue { callee, args, .. } => {
                    mark(*callee);
                    for (value, _) in args {
                        mark(*value);
                    }
                }
                LirInstr::Call { args, .. } => {
                    for (value, _) in args {
                        mark(*value);
                    }
                }
                LirInstr::Bin { lhs, rhs, .. } => {
                    mark(*lhs);
                    mark(*rhs);
                }
                LirInstr::BinK { lhs, .. } => mark(*lhs),
                LirInstr::Tern {
                    lhs, rhs, addend, ..
                } => {
                    mark(*lhs);
                    mark(*rhs);
                    mark(*addend);
                }
                LirInstr::Un { operand, .. } => mark(*operand),
            }
        }
        match &region.term {
            LirTerm::Ret(values, _)
            | LirTerm::Jmp { args: values, .. }
            | LirTerm::Suspend { args: values, .. } => {
                for value in values {
                    mark(*value);
                }
            }
            LirTerm::Yield { values, args, .. } => {
                for value in values.iter().chain(args.iter()) {
                    mark(*value);
                }
            }
            LirTerm::Br {
                cond,
                then_args,
                else_args,
                ..
            } => {
                mark(*cond);
                for value in then_args.iter().chain(else_args) {
                    mark(*value);
                }
            }
            LirTerm::PollPending(_) | LirTerm::Unreachable => {}
        }
    }
    escaping
}

/// Rewrite non-escaping heap allocations that fit into frame slots. Returns
/// how many were promoted so the caller can report it. Escaping allocations
/// stay as `Alloc`; silently turning one into `alloca` would return dangling
/// storage from native functions.
pub fn promote(f: &mut LirFn, elem_sizes: &dyn Fn(&LirTy) -> u32) -> usize {
    let escaping = escaping_allocations(f);
    let mut promoted = 0;
    for region in &mut f.regions {
        for index in 0..region.instrs.len() {
            let result = region.result_of(index);
            if result.is_some_and(|value| escaping.contains(&value)) {
                continue;
            }
            if let LirInstr::Alloc { ty, count } = &mut region.instrs[index] {
                let plan = PromotePlan {
                    elem_size: elem_sizes(ty),
                    count: *count,
                };
                if plan_frame(&plan) == FramePlan::Stack {
                    region.instrs[index] = FramePlan::Stack.instr_count(ty.clone(), *count);
                    promoted += 1;
                }
            }
        }
    }
    if promoted > 0 {
        f.compute_hash();
    }
    promoted
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn boundary_is_exactly_4096_bytes() {
        let fits = PromotePlan {
            elem_size: 1,
            count: STACK_PROMOTION_LIMIT,
        };
        assert_eq!(plan_frame(&fits), FramePlan::Stack);
        let too_big = PromotePlan {
            elem_size: 1,
            count: STACK_PROMOTION_LIMIT + 1,
        };
        assert_eq!(plan_frame(&too_big), FramePlan::Heap);
    }

    #[test]
    fn wide_elements_promote_fewer() {
        let plan = PromotePlan {
            elem_size: 64,
            count: 64,
        };
        assert_eq!(plan_frame(&plan), FramePlan::Stack);
        let plan = PromotePlan {
            elem_size: 64,
            count: 65,
        };
        assert_eq!(plan_frame(&plan), FramePlan::Heap);
    }

    #[test]
    fn zero_length_stays_on_the_heap() {
        let plan = PromotePlan {
            elem_size: 1,
            count: 0,
        };
        assert_eq!(plan_frame(&plan), FramePlan::Heap);
    }

    #[test]
    fn frame_slots_are_64_byte_aligned() {
        match FramePlan::Stack.instr(LirTy::int(8, false)) {
            LirInstr::Alloca { align, .. } => assert_eq!(align, 64),
            other => panic!("expected alloca, got {other:?}"),
        }
    }

    fn allocation_function(term: LirTerm) -> LirFn {
        LirFn {
            name: "allocation".into(),
            core_hash: lattice_ast::Hash::zero(),
            hash: lattice_ast::Hash::zero(),
            params: Vec::new(),
            rets: Vec::new(),
            entry: 0,
            regions: vec![crate::lir::LirRegion {
                id: 0,
                label: "entry".into(),
                params: Vec::new(),
                instrs: vec![LirInstr::Alloc {
                    ty: LirTy::int(8, false),
                    count: 4,
                }],
                results: vec![Some(0)],
                term,
            }],
            is_poll: false,
            state_slots: Vec::new(),
            calls: Vec::new(),
        }
    }

    #[test]
    fn local_allocation_preserves_its_array_length() {
        let mut f = allocation_function(LirTerm::Ret(Vec::new(), Vec::new()));
        assert_eq!(promote(&mut f, &|ty| ty.size().unwrap_or(1)), 1);
        match &f.regions[0].instrs[0] {
            LirInstr::Alloca { ty, .. } => assert_eq!(
                ty,
                &LirTy::Arr {
                    elem: Box::new(LirTy::int(8, false)),
                    len: 4,
                }
            ),
            other => panic!("expected promoted allocation, got {other:?}"),
        }
    }

    #[test]
    fn length_observed_allocation_stays_on_the_heap() {
        let mut f = allocation_function(LirTerm::Ret(vec![1], Vec::new()));
        f.rets = vec![LirTy::u64()];
        f.regions[0].instrs.push(LirInstr::Len(0));
        f.regions[0].results.push(Some(1));
        assert_eq!(promote(&mut f, &|ty| ty.size().unwrap_or(1)), 0);
        assert!(matches!(
            f.regions[0].instrs[0],
            LirInstr::Alloc { count: 4, .. }
        ));
    }

    #[test]
    fn returned_allocation_is_not_promoted_to_a_dangling_frame_slot() {
        let mut f = allocation_function(LirTerm::Ret(vec![0], Vec::new()));
        f.rets = vec![LirTy::Ptr {
            to: Box::new(LirTy::int(8, false)),
            mutable: true,
        }];
        assert_eq!(promote(&mut f, &|ty| ty.size().unwrap_or(1)), 0);
        assert!(matches!(
            f.regions[0].instrs[0],
            LirInstr::Alloc { count: 4, .. }
        ));
    }
}
