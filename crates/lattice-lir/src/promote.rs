//! Stack promotion and its budget (SPEC §11.1).
//!
//! An `Arr` whose whole storage is at most 4096 bytes becomes a frame slot
//! (`alloca`, 64-byte aligned). Anything larger, and anything with an unknown
//! length, stays on the heap: promotion is an optimisation, never a proof, so it
//! fails towards the heap.

use crate::lir::{LirInstr, LirTy};
use crate::{ALLOC_ALIGN, STACK_PROMOTION_LIMIT};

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
    /// The LIR instruction this plan denotes.
    pub fn instr(self, ty: LirTy) -> LirInstr {
        match self {
            FramePlan::Stack => LirInstr::Alloca {
                ty,
                align: ALLOC_ALIGN,
            },
            FramePlan::Heap => LirInstr::Alloc { ty, count: 1 },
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

/// Rewrite heap allocations that fit into frame slots. Returns how many were
/// promoted so the caller can report it.
pub fn promote(f: &mut crate::lir::LirFn, elem_sizes: &dyn Fn(&LirTy) -> u32) -> usize {
    let mut promoted = 0;
    for r in &mut f.regions {
        for ins in &mut r.instrs {
            if let LirInstr::Alloc { ty, count } = ins {
                let plan = PromotePlan {
                    elem_size: elem_sizes(ty),
                    count: *count,
                };
                if plan_frame(&plan) == FramePlan::Stack {
                    *ins = LirInstr::Alloca {
                        ty: ty.clone(),
                        align: ALLOC_ALIGN,
                    };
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
}
