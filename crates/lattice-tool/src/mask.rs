//! The opcode mask and its statistics (§5, §11.4).
//!
//! The mask is a stable bit set over opcode *families*: `lat mcp --mask` prints it,
//! and the conformance matrix iterates exactly these bits, so a family that is not
//! in the mask is not tested and cannot be claimed.

use lattice_ast::core::{CoreFn, CoreProgram, Op};

/// The opcode families, in a fixed order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OpcodeFamily {
    Arith,
    Div,
    Mod,
    Neg,
    MinMax,
    Bit,
    Cmp,
    Cnt,
    Float,
    Cast,
    Alloc,
    Mem,
    Raw,
    Atomic,
    Concurrency,
    Algebraic,
    Control,
    Fold,
    Par,
    Future,
    Chor,
    Ffi,
    Ghost,
}

impl OpcodeFamily {
    /// Every family, in bit order.
    pub const ALL: [OpcodeFamily; 23] = [
        OpcodeFamily::Arith,
        OpcodeFamily::Div,
        OpcodeFamily::Mod,
        OpcodeFamily::Neg,
        OpcodeFamily::MinMax,
        OpcodeFamily::Bit,
        OpcodeFamily::Cmp,
        OpcodeFamily::Cnt,
        OpcodeFamily::Float,
        OpcodeFamily::Cast,
        OpcodeFamily::Alloc,
        OpcodeFamily::Mem,
        OpcodeFamily::Raw,
        OpcodeFamily::Atomic,
        OpcodeFamily::Concurrency,
        OpcodeFamily::Algebraic,
        OpcodeFamily::Control,
        OpcodeFamily::Fold,
        OpcodeFamily::Par,
        OpcodeFamily::Future,
        OpcodeFamily::Chor,
        OpcodeFamily::Ffi,
        OpcodeFamily::Ghost,
    ];

    pub fn bit(self) -> u32 {
        Self::ALL.iter().position(|f| *f == self).unwrap_or(0) as u32
    }

    pub fn name(self) -> &'static str {
        match self {
            OpcodeFamily::Arith => "arith",
            OpcodeFamily::Div => "div",
            OpcodeFamily::Mod => "mod",
            OpcodeFamily::Neg => "neg",
            OpcodeFamily::MinMax => "minmax",
            OpcodeFamily::Bit => "bit",
            OpcodeFamily::Cmp => "cmp",
            OpcodeFamily::Cnt => "count",
            OpcodeFamily::Float => "float",
            OpcodeFamily::Cast => "cast",
            OpcodeFamily::Alloc => "alloc",
            OpcodeFamily::Mem => "mem",
            OpcodeFamily::Raw => "raw",
            OpcodeFamily::Atomic => "atomic",
            OpcodeFamily::Concurrency => "concurrency",
            OpcodeFamily::Algebraic => "algebraic",
            OpcodeFamily::Control => "control",
            OpcodeFamily::Fold => "fold",
            OpcodeFamily::Par => "par",
            OpcodeFamily::Future => "future",
            OpcodeFamily::Chor => "chor",
            OpcodeFamily::Ffi => "ffi",
            OpcodeFamily::Ghost => "ghost",
        }
    }

    /// Map Core's opcode family string (§5) onto a mask bit.
    ///
    /// The vocabulary is the one `Op::family` produces; the classifier is written
    /// out rather than prefix-matched, so a new opcode must be given a family
    /// deliberately instead of silently falling into one by spelling.
    pub fn from_name(name: &str) -> Option<OpcodeFamily> {
        // A family always answers to its own name, so `mask --only mem` works.
        if let Some(f) = OpcodeFamily::ALL.iter().find(|f| f.name() == name) {
            return Some(*f);
        }
        Some(match name {
            "arith" | "add" | "sub" | "mul" => OpcodeFamily::Arith,
            "div" => OpcodeFamily::Div,
            "mod" => OpcodeFamily::Mod,
            "neg" => OpcodeFamily::Neg,
            "mid" | "min" | "max" | "minmax" => OpcodeFamily::MinMax,
            "bit" => OpcodeFamily::Bit,
            "cmp" | "not" => OpcodeFamily::Cmp,
            "count" | "cnt" => OpcodeFamily::Cnt,
            "farith" | "fadd" | "fsub" | "fmul" | "fdiv" | "fneg" | "fabs" | "fsqrt" | "fmin"
            | "fmax" | "ffloor" | "fceil" | "ftrunc" | "ffma" | "fcmp" | "is_nan" | "is_finite"
            | "float" => OpcodeFamily::Float,
            "cast" => OpcodeFamily::Cast,
            "alloc" | "try_alloc" | "alloc_fill" | "free" => OpcodeFamily::Alloc,
            "len" | "read" | "write" | "copy" | "slice_view" | "copy_slice" | "arr_len_set"
            | "crisp_arr" => OpcodeFamily::Mem,
            "matmul" | "reduce" | "scan" | "tensor_shape" | "reshape" | "slice_tensor"
            | "vec_splat" | "vec_load" | "vec_store" | "vec_extract" | "vec_insert"
            | "vec_arith" => OpcodeFamily::Algebraic,
            "ptr_load" | "ptr_store" | "ptr_offset" | "ptr_is_null" | "volatile_load"
            | "volatile_store" => OpcodeFamily::Raw,
            "atomic" => OpcodeFamily::Atomic,
            "arc_new" | "arc_clone" | "arc_borrow" | "arc_drop" | "cell_new"
            | "cell_try_acquire" | "cell_release" | "cell_into_inner" | "box_new"
            | "box_into_inner" | "chan_send" | "chan_recv" | "mutex_lock" | "mutex_unlock"
            | "concurrency" => OpcodeFamily::Concurrency,
            "construct" | "field" | "field_set" | "project" | "inject" | "tuple" | "pack"
            | "unpack" | "algebraic" => OpcodeFamily::Algebraic,
            "call" | "if" | "match" | "loop" | "ret" | "unreachable" | "grad" => {
                OpcodeFamily::Control
            }
            "fold" | "fold_next" | "fold_done" => OpcodeFamily::Fold,
            "par_join" | "par" => OpcodeFamily::Par,
            "future_new" | "poll" | "spawn" | "join" | "cancel" | "future" => OpcodeFamily::Future,
            "send" | "send_tag" | "chor" => OpcodeFamily::Chor,
            "ffi_call" | "cap_check" | "ffi" => OpcodeFamily::Ffi,
            "assert" | "ghost" => OpcodeFamily::Ghost,
            _ => return None,
        })
    }
}

/// A set of families.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct OpcodeMask(pub u32);

impl OpcodeMask {
    pub fn insert(&mut self, f: OpcodeFamily) {
        self.0 |= 1 << f.bit();
    }
    pub fn contains(&self, f: OpcodeFamily) -> bool {
        self.0 & (1 << f.bit()) != 0
    }
    pub fn union(&self, other: &OpcodeMask) -> OpcodeMask {
        OpcodeMask(self.0 | other.0)
    }
    /// The families present, in bit order.
    pub fn families(&self) -> Vec<OpcodeFamily> {
        OpcodeFamily::ALL
            .iter()
            .copied()
            .filter(|f| self.contains(*f))
            .collect()
    }
    /// The `0x…` form `lat mcp --mask` prints.
    pub fn hex(&self) -> String {
        format!("0x{:06x}", self.0)
    }
    /// A family name list, as `--mask --stats` prints it.
    pub fn names(&self) -> Vec<&'static str> {
        self.families().iter().map(|f| f.name()).collect()
    }
}

/// The mask of a whole program.
pub fn opcode_mask(program: &CoreProgram) -> OpcodeMask {
    let mut m = OpcodeMask::default();
    for f in &program.functions {
        for r in &f.regions {
            for ins in &r.instrs {
                if let Some(fam) = OpcodeFamily::from_name(ins.op.family()) {
                    m.insert(fam);
                }
            }
        }
    }
    m
}

/// The mask of one function.
pub fn function_mask(f: &CoreFn) -> OpcodeMask {
    let mut m = OpcodeMask::default();
    for r in &f.regions {
        for ins in &r.instrs {
            if let Some(fam) = OpcodeFamily::from_name(ins.op.family()) {
                m.insert(fam);
            }
        }
    }
    m
}

/// The families with no opcode in the program.
pub fn absent(mask: &OpcodeMask) -> Vec<&'static str> {
    OpcodeFamily::ALL
        .iter()
        .filter(|f| !mask.contains(**f))
        .map(|f| f.name())
        .collect()
}

/// `Op`'s family string, re-exported for callers that want the raw name.
pub fn op_family(op: &Op) -> &'static str {
    op.family()
}

#[cfg(test)]
mod tests {
    use super::*;
    use lattice_ast::core::{ArithKind, ArithMode, CoreInstr, CoreRegion, PrimTy, Terminator};

    fn instr(op: Op) -> CoreInstr {
        CoreInstr {
            result: None,
            op,
            operands: Vec::new(),
            lits: Vec::new(),
            cert: None,
            trap: false,
            result_ty: None,
            signature: None,
        }
    }

    fn program(ops: Vec<Op>) -> CoreProgram {
        let mut f = CoreFn {
            hash: lattice_ast::Hash::zero(),
            name: "f".into(),
            params: Vec::new(),
            rets: Vec::new(),
            entry: 0,
            regions: Vec::new(),
            kind: lattice_ast::core::FnKind::Sync,
            eff: Vec::new(),
            cost: Vec::new(),
        };
        f.regions.push(CoreRegion {
            id: 0,
            label: "entry".into(),
            params: Vec::new(),
            instrs: ops.into_iter().map(instr).collect(),
            term: Terminator::Ret(Vec::new(), Vec::new()),
        });
        CoreProgram { functions: vec![f] }
    }

    #[test]
    fn families_map_to_bits() {
        for f in OpcodeFamily::ALL {
            assert!(f.bit() < 32);
        }
        let mut seen = Vec::new();
        for f in OpcodeFamily::ALL {
            assert!(!seen.contains(&f.bit()), "duplicate bit for {}", f.name());
            seen.push(f.bit());
        }
    }

    #[test]
    fn a_mask_records_only_what_appears() {
        let p = program(vec![
            Op::Arith {
                kind: ArithKind::Add,
                ty: PrimTy::U32,
                mode: ArithMode::Wrap,
            },
            Op::FNeg(lattice_ast::core::FloatTy::F64),
            Op::Ghost {
                note: "proof".into(),
            },
        ]);
        let m = opcode_mask(&p);
        assert!(m.contains(OpcodeFamily::Arith));
        assert!(m.contains(OpcodeFamily::Float));
        assert!(m.contains(OpcodeFamily::Ghost));
        assert!(!m.contains(OpcodeFamily::Chor));
        assert_eq!(m.names(), vec!["arith", "float", "ghost"]);
        assert!(absent(&m).contains(&"ffi"));
    }

    #[test]
    fn the_hex_form_is_stable() {
        let p = program(vec![Op::Arith {
            kind: ArithKind::Add,
            ty: PrimTy::U32,
            mode: ArithMode::Wrap,
        }]);
        assert_eq!(opcode_mask(&p).hex(), "0x000001");
    }

    #[test]
    fn masks_union() {
        let a = program(vec![Op::ChanSend]);
        let b = program(vec![Op::FNeg(lattice_ast::core::FloatTy::F32)]);
        let u = opcode_mask(&a).union(&opcode_mask(&b));
        assert!(u.contains(OpcodeFamily::Concurrency));
        assert!(u.contains(OpcodeFamily::Float));
    }

    #[test]
    fn every_family_name_round_trips() {
        for f in OpcodeFamily::ALL {
            assert_eq!(OpcodeFamily::from_name(f.name()), Some(f), "{}", f.name());
        }
    }
}
