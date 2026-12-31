//! The native side of the opcode matrix: one emitted LIR function per distinct
//! operation, compiled by clang and driven in a single process. The VM is still
//! checked against the independent reference in `conformance.rs`; this module
//! additionally compares every VM result with the emitted LLVM result.

use super::{Case, FpMode};
use crate::value::Value;
use lattice_ast::core::{FloatTy, ReduceOrder};
use lattice_ast::Hash;
use lattice_lir::lir::{LirFn, LirInstr, LirProgram, LirRegion, LirTerm, LirTy};
use lattice_llvm::emit::{emit_module, EmitOptions};
use lattice_llvm::toolchain::Toolchain;
use lattice_llvm::verify::verify_ir;
use std::fmt::Write as _;
use std::fs::{self, File};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Op {
    Bin(&'static str, LirTy),
    Tern(&'static str, LirTy),
    Un(&'static str, LirTy),
    FloatCmp(&'static str, LirTy),
    /// An integer comparison. It is its own operation rather than a `Bin` because
    /// the result is `bool`, and because the predicate has to be interpreted with
    /// the operand's signedness — the matrix cell that D-69 walked straight
    /// through while it enumerated arithmetic only.
    IntCmp(&'static str, LirTy),
    /// A structured scalar reduction over `count` inputs. The native harness
    /// supplies up to four inputs; both backends lower this one LIR operation
    /// through the shared ordered plan rather than a runtime primitive. `order`
    /// is part of the operation because seq and tree are not interchangeable.
    Reduce {
        op: &'static str,
        ty: LirTy,
        count: usize,
        order: ReduceOrder,
    },
    Cast(LirTy, LirTy),
}

impl Op {
    fn inputs(&self) -> Vec<LirTy> {
        match self {
            Op::Bin(_, ty) | Op::FloatCmp(_, ty) | Op::IntCmp(_, ty) => {
                vec![ty.clone(), ty.clone()]
            }
            Op::Tern(_, ty) => vec![ty.clone(), ty.clone(), ty.clone()],
            Op::Un(_, ty) => vec![ty.clone()],
            Op::Reduce { ty, count, .. } => vec![ty.clone(); *count],
            Op::Cast(from, _) => vec![from.clone()],
        }
    }

    fn output(&self) -> LirTy {
        match self {
            Op::Bin(_, ty) | Op::Tern(_, ty) | Op::Un(_, ty) | Op::Reduce { ty, .. } => ty.clone(),
            Op::FloatCmp(_, _) | Op::IntCmp(_, _) => LirTy::Bool,
            Op::Cast(_, to) => to.clone(),
        }
    }

    fn instructions(&self) -> Vec<LirInstr> {
        if let Op::Reduce {
            op,
            ty,
            count,
            order,
        } = self
        {
            return vec![LirInstr::Reduce {
                op: (*op).into(),
                args: (0..*count).map(|value| value as u32).collect(),
                order: *order,
                ty: ty.clone(),
            }];
        }
        let instruction = match self {
            Op::Bin(op, ty) => LirInstr::Bin {
                op: (*op).into(),
                lhs: 0,
                rhs: 1,
                ty: ty.clone(),
            },
            Op::Tern(op, ty) => LirInstr::Tern {
                op: (*op).into(),
                lhs: 0,
                rhs: 1,
                addend: 2,
                ty: ty.clone(),
            },
            Op::Un(op, ty) => LirInstr::Un {
                op: (*op).into(),
                operand: 0,
                ty: ty.clone(),
            },
            Op::FloatCmp(pred, ty) => LirInstr::Bin {
                op: format!("fcmp:{pred}"),
                lhs: 0,
                rhs: 1,
                ty: ty.clone(),
            },
            Op::IntCmp(pred, ty) => LirInstr::Bin {
                op: format!("cmp:{pred}"),
                lhs: 0,
                rhs: 1,
                ty: ty.clone(),
            },
            Op::Cast(from, to) => LirInstr::Cast {
                from: from.clone(),
                to: to.clone(),
                value: 0,
            },
            Op::Reduce { .. } => unreachable!("reductions returned above"),
        };
        vec![instruction]
    }

    fn function(&self, index: usize) -> LirFn {
        let params: Vec<(u32, LirTy)> = self
            .inputs()
            .into_iter()
            .enumerate()
            .map(|(i, ty)| (i as u32, ty))
            .collect();
        // A structured Reduce is one LIR instruction with one result, even
        // though its lowering contains several binary steps.
        let result = params.len() as u32;
        let mut f = LirFn {
            name: format!("matrix_{index}"),
            core_hash: Hash::zero(),
            hash: Hash::zero(),
            params,
            rets: vec![self.output()],
            entry: 0,
            regions: vec![LirRegion {
                id: 0,
                label: "entry".into(),
                params: Vec::new(),
                instrs: self.instructions(),
                results: vec![Some(result)],
                term: LirTerm::Ret(vec![result], Vec::new()),
            }],
            is_poll: false,
            state_slots: Vec::new(),
            calls: Vec::new(),
        };
        f.compute_hash();
        f
    }

    fn label(&self) -> String {
        match self {
            Op::Bin(op, ty) | Op::Tern(op, ty) | Op::Un(op, ty) => {
                format!("{op} {}", ty_label(ty))
            }
            Op::FloatCmp(pred, ty) => format!("fcmp:{pred} {}", ty_label(ty)),
            Op::IntCmp(pred, ty) => format!("cmp:{pred} {}", ty_label(ty)),
            Op::Reduce {
                op,
                ty,
                count,
                order,
            } => {
                let order = match order {
                    ReduceOrder::Seq => "seq",
                    ReduceOrder::Tree => "tree",
                };
                format!("reduce{count} {order} {op} {}", ty_label(ty))
            }
            Op::Cast(from, to) => format!("{}->{}", ty_label(from), ty_label(to)),
        }
    }

    fn vm_value(&self, value: &Value) -> NativeValue {
        match (self.output(), value) {
            (LirTy::Bool, Value::Bool(b)) => NativeValue::Value(u64::from(*b)),
            (LirTy::Int { bits, .. }, Value::Int(i)) => {
                NativeValue::Value(normalize_int(*i as u64, bits))
            }
            (LirTy::Float { kind }, Value::Float(_)) => value
                .as_float()
                .map(|f| NativeValue::Value(float_bits(f, kind)))
                .unwrap_or(NativeValue::Invalid),
            _ => NativeValue::Invalid,
        }
    }

    fn same(&self, a: &NativeValue, b: &NativeValue) -> bool {
        match (a, b) {
            (NativeValue::Trap, NativeValue::Trap) => true,
            (NativeValue::Value(x), NativeValue::Value(y)) => match self.output() {
                LirTy::Float { kind } => {
                    let x = from_float_bits(*x, kind);
                    let y = from_float_bits(*y, kind);
                    if x.is_nan() || y.is_nan() {
                        x.is_nan() && y.is_nan()
                    } else {
                        x.to_bits() == y.to_bits()
                    }
                }
                LirTy::Int { bits, .. } => normalize_int(*x, bits) == normalize_int(*y, bits),
                LirTy::Bool => (x & 1) == (y & 1),
                _ => false,
            },
            _ => false,
        }
    }

    fn show(&self, value: &NativeValue) -> String {
        match value {
            NativeValue::Trap => "trap".into(),
            NativeValue::Invalid => "non-scalar VM value".into(),
            NativeValue::Value(raw) => match self.output() {
                LirTy::Bool => (raw & 1 != 0).to_string(),
                LirTy::Int { bits, signed } => int_value(*raw, bits, signed).to_string(),
                LirTy::Float { kind } => {
                    let f = from_float_bits(*raw, kind);
                    if f.is_nan() {
                        "NaN".into()
                    } else {
                        format!("{f:?}")
                    }
                }
                _ => format!("{raw:016x}"),
            },
        }
    }
}

fn ty_label(ty: &LirTy) -> String {
    match ty {
        LirTy::Bool => "bool".into(),
        LirTy::Int { bits, signed } => format!("{}{bits}", if *signed { "i" } else { "u" }),
        LirTy::Float { kind } => kind.name().to_string(),
        _ => "unsupported".into(),
    }
}

pub(super) fn float_bits(f: f64, kind: FloatTy) -> u64 {
    // The edge list stores the signalling marker as f64 so it can share the
    // VM/reference path. Restore its signalling bits at the operation's own
    // width, so the native side meets a genuine sNaN in every format.
    if f.to_bits() == 0x7ff0_0000_0000_0001 {
        return match kind {
            FloatTy::F16 => 0x7c01,
            FloatTy::BF16 => 0x7f81,
            FloatTy::F32 => 0x7f80_0001,
            FloatTy::F64 => 0x7ff0_0000_0000_0001,
        };
    }
    kind.to_bits(f)
}

fn from_float_bits(raw: u64, kind: FloatTy) -> f64 {
    kind.from_bits(raw)
}

fn normalize_int(raw: u64, bits: u8) -> u64 {
    if bits >= 64 {
        raw
    } else {
        raw & ((1u64 << bits) - 1)
    }
}

fn int_value(raw: u64, bits: u8, signed: bool) -> i128 {
    let raw = normalize_int(raw, bits);
    if signed && bits == 64 {
        raw as i64 as i128
    } else if signed && bits < 64 && raw & (1u64 << (bits - 1)) != 0 {
        raw as i128 - (1i128 << bits)
    } else {
        raw as i128
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum NativeValue {
    Value(u64),
    Trap,
    Invalid,
}

struct Request {
    case: usize,
    op: usize,
    a: u64,
    b: u64,
    c: u64,
    d: u64,
    vm: NativeValue,
}

#[derive(Default)]
pub(super) struct Native {
    ops: Vec<Op>,
    requests: Vec<Request>,
}

/// Outcome of the AArch64 compile leg (§16 suite 20, D-49): the matrix IR
/// is compiled for `aarch64-linux-gnu` — compile evidence only; execution
/// on AArch64 is not claimed (no AArch64 host or emulator here, D-11).
pub(super) enum Aarch64Compile {
    Compiled,
    /// This clang has no AArch64 backend (the probe refused the target).
    Skipped(String),
    /// The backend exists but the emitted matrix IR does not compile for it.
    Failed(String),
}

impl Native {
    pub(super) fn record(&mut self, case: usize, op: Op, a: u64, b: u64, vm: Option<&Value>) {
        self.record_with_operands(case, op, [a, b, 0, 0], vm);
    }

    pub(super) fn record3(
        &mut self,
        case: usize,
        op: Op,
        a: u64,
        b: u64,
        c: u64,
        vm: Option<&Value>,
    ) {
        self.record_with_operands(case, op, [a, b, c, 0], vm);
    }

    pub(super) fn record4(&mut self, case: usize, op: Op, operands: [u64; 4], vm: Option<&Value>) {
        self.record_with_operands(case, op, operands, vm);
    }

    fn record_with_operands(
        &mut self,
        case: usize,
        op: Op,
        operands: [u64; 4],
        vm: Option<&Value>,
    ) {
        let [a, b, c, d] = operands;
        let index = self.ops.iter().position(|o| o == &op).unwrap_or_else(|| {
            self.ops.push(op.clone());
            self.ops.len() - 1
        });
        self.requests.push(Request {
            case,
            op: index,
            a,
            b,
            c,
            d,
            vm: vm.map_or(NativeValue::Trap, |v| op.vm_value(v)),
        });
    }

    fn matrix_ir(&self, mode: FpMode) -> Result<String, String> {
        let program = LirProgram {
            functions: self
                .ops
                .iter()
                .enumerate()
                .map(|(i, op)| op.function(i))
                .collect(),
            exports: Default::default(),
            layouts: Default::default(),
            aggregates: Default::default(),
        };
        let ir = emit_module(
            &program,
            &EmitOptions {
                strict_fp: mode == FpMode::Strict,
                ..EmitOptions::default()
            },
        )
        .map_err(|e| e.to_string())?;
        verify_ir(&ir)
            .map_err(|errors| format!("emitted LLVM IR failed verification: {:?}", errors))?;
        Ok(ir)
    }

    /// Compile the matrix IR for `aarch64-linux-gnu`. A clang without an
    /// AArch64 backend skips honestly (probe first); a backend that exists
    /// but refuses the emitted IR is a failure, not a skip.
    pub(super) fn compile_aarch64(&self, toolchain: &Toolchain, mode: FpMode) -> Aarch64Compile {
        let Some(clang) = toolchain.clang.as_ref() else {
            return Aarch64Compile::Skipped("no clang on PATH".into());
        };
        let ir = match self.matrix_ir(mode) {
            Ok(ir) => ir,
            Err(error) => return Aarch64Compile::Failed(error),
        };
        let temp = match TempDir::new() {
            Ok(temp) => temp,
            Err(e) => {
                return Aarch64Compile::Skipped(format!("cannot create temp dir: {e}"));
            }
        };
        let probe = temp.0.join("probe.ll");
        let probe_obj = temp.0.join("probe.o");
        let probe_ir = "target triple = \"aarch64-unknown-linux-gnu\"\ndefine i32 @lat_a64_probe() { ret i32 0 }\n";
        if let Err(e) = fs::write(&probe, probe_ir) {
            return Aarch64Compile::Skipped(format!("cannot write AArch64 probe IR: {e}"));
        }
        if let Err(error) = run_command(
            Command::new(clang)
                .arg("-target")
                .arg("aarch64-linux-gnu")
                .arg("-c")
                .arg(&probe)
                .arg("-o")
                .arg(&probe_obj),
            "clang AArch64 backend probe",
        ) {
            return Aarch64Compile::Skipped(error);
        }
        let ir_path = temp.0.join("matrix-a64.ll");
        let object = temp.0.join("matrix-a64.o");
        if let Err(e) = fs::write(&ir_path, ir) {
            return Aarch64Compile::Failed(format!("cannot write AArch64 matrix IR: {e}"));
        }
        match run_command(
            Command::new(clang)
                .arg("-O0")
                .arg("-target")
                .arg("aarch64-linux-gnu")
                .arg("-c")
                .arg(&ir_path)
                .arg("-o")
                .arg(&object),
            "clang compiling matrix IR for AArch64",
        ) {
            Ok(_) => Aarch64Compile::Compiled,
            Err(error) => Aarch64Compile::Failed(error),
        }
    }

    pub(super) fn execute(
        &self,
        toolchain: &Toolchain,
        mode: FpMode,
    ) -> Result<Vec<NativeValue>, String> {
        let clang = toolchain.clang.as_ref().ok_or("no clang on PATH")?;
        let ir = self.matrix_ir(mode)?;
        let temp =
            TempDir::new().map_err(|e| format!("cannot create LLVM matrix directory: {e}"))?;
        let ir_path = temp.0.join("matrix.ll");
        let object = temp.0.join("matrix.o");
        let harness = temp.0.join("harness.c");
        let executable = temp
            .0
            .join(format!("matrix{}", std::env::consts::EXE_SUFFIX));
        let input = temp.0.join("input");
        fs::write(&ir_path, ir).map_err(|e| format!("cannot write LLVM matrix IR: {e}"))?;
        fs::write(&harness, self.harness())
            .map_err(|e| format!("cannot write LLVM matrix harness: {e}"))?;
        let mut data = String::new();
        for (i, request) in self.requests.iter().enumerate() {
            let _ = writeln!(
                data,
                "{i} {} {:016x} {:016x} {:016x} {:016x}",
                request.op, request.a, request.b, request.c, request.d
            );
        }
        fs::write(&input, data).map_err(|e| format!("cannot write LLVM matrix input: {e}"))?;
        run_command(
            Command::new(clang)
                .arg("-O0")
                .arg("-c")
                .arg(&ir_path)
                .arg("-o")
                .arg(&object),
            "clang compiling emitted LLVM IR",
        )?;
        run_command(
            Command::new(clang)
                .arg("-O0")
                .arg(&harness)
                .arg(&object)
                .arg("-o")
                .arg(&executable)
                .arg("-lm"),
            "clang linking LLVM matrix harness",
        )?;
        let input = File::open(input).map_err(|e| format!("cannot open LLVM matrix input: {e}"))?;
        let output = Command::new(&executable)
            .stdin(Stdio::from(input))
            .output()
            .map_err(|e| format!("LLVM matrix executable: {e}"))?;
        if !output.status.success() {
            let stdout = String::from_utf8_lossy(&output.stdout);
            let last = stdout
                .lines()
                .last()
                .and_then(|line| line.split_whitespace().next()?.parse::<usize>().ok());
            let next = last.map_or(0, |i| i + 1);
            let at = self
                .requests
                .get(next)
                .map(|r| {
                    format!(
                        "case {next} ({}, operands {:016x} {:016x} {:016x} {:016x})",
                        self.ops[r.op].label(),
                        r.a,
                        r.b,
                        r.c,
                        r.d
                    )
                })
                .unwrap_or_else(|| format!("after {} cases", self.requests.len()));
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(format!(
                "LLVM matrix executable failed ({}), {at}: {}",
                output.status,
                stderr.trim()
            ));
        }
        let stdout = String::from_utf8(output.stdout)
            .map_err(|e| format!("invalid LLVM matrix output: {e}"))?;
        let mut results = Vec::with_capacity(self.requests.len());
        for (i, line) in stdout.lines().enumerate() {
            let parts: Vec<_> = line.split_whitespace().collect();
            if parts.first().and_then(|s| s.parse::<usize>().ok()) != Some(i) {
                return Err(format!(
                    "LLVM matrix output has an invalid case index at line {}: {line}",
                    i + 1
                ));
            }
            let result = match parts.as_slice() {
                [_, "t"] => NativeValue::Trap,
                [_, "v", raw] => NativeValue::Value(
                    u64::from_str_radix(raw, 16)
                        .map_err(|e| format!("invalid LLVM matrix value at case {i}: {e}"))?,
                ),
                _ => return Err(format!("invalid LLVM matrix output at case {i}: {line}")),
            };
            results.push(result);
        }
        if results.len() != self.requests.len() {
            return Err(format!(
                "LLVM matrix returned {} results, expected {}",
                results.len(),
                self.requests.len()
            ));
        }
        Ok(results)
    }

    pub(super) fn compare(&self, cases: &mut [Case], results: &[NativeValue]) -> usize {
        for (request, result) in self.requests.iter().zip(results) {
            let op = &self.ops[request.op];
            if !op.same(&request.vm, result) {
                let case = &mut cases[request.case];
                case.ok = false;
                case.actual = format!(
                    "VM {}; LLVM {} ({})",
                    case.actual,
                    op.show(result),
                    op.label()
                );
            }
        }
        results.len()
    }

    fn harness(&self) -> String {
        let mut out = String::from(C_HEADER);
        for (index, op) in self.ops.iter().enumerate() {
            let inputs = op
                .inputs()
                .iter()
                .map(c_type)
                .collect::<Vec<_>>()
                .join(", ");
            let _ = writeln!(
                out,
                "extern {} lat_matrix_{index}({inputs});",
                c_type(&op.output())
            );
        }
        out.push_str("\nint main(void) {\n  setvbuf(stdout, NULL, _IONBF, 0);\n  size_t index, op; uint64_t x, y, z, w;\n  while (1) {\n    int n = scanf(\"%zu %zu %\" SCNx64 \" %\" SCNx64 \" %\" SCNx64 \" %\" SCNx64, &index, &op, &x, &y, &z, &w);\n    if (n == EOF) break;\n    if (n != 6) return 2;\n    uint64_t out = 0; int trap = 0;\n    switch (op) {\n");
        for (index, op) in self.ops.iter().enumerate() {
            let _ = writeln!(out, "      case {index}: {{");
            if let Some(guard) = op.guard() {
                let _ = writeln!(out, "{guard}");
            }
            let _ = writeln!(out, "        out = {}; break;", op.call(index));
            out.push_str("      }\n");
        }
        out.push_str("      default: return 2;\n    }\n    if (trap) printf(\"%zu t\\n\", index);\n    else printf(\"%zu v %016\" PRIx64 \"\\n\", index, out);\n  }\n  return ferror(stdin) ? 2 : 0;\n}\n");
        out
    }
}

impl Op {
    fn call(&self, index: usize) -> String {
        let args = self
            .inputs()
            .iter()
            .enumerate()
            .map(|(i, ty)| {
                let raw = match i {
                    0 => "x",
                    1 => "y",
                    2 => "z",
                    3 => "w",
                    _ => unreachable!("matrix native ABI supports at most four inputs"),
                };
                match ty.float_kind() {
                    Some(FloatTy::F32) => format!("f32((uint32_t){raw})"),
                    Some(FloatTy::F16) => format!("f16((uint16_t){raw})"),
                    Some(FloatTy::BF16) => format!("bf16((uint16_t){raw})"),
                    Some(FloatTy::F64) => format!("f64({raw})"),
                    None => format!("({}){raw}", c_type(ty)),
                }
            })
            .collect::<Vec<_>>()
            .join(", ");
        let call = format!("lat_matrix_{index}({args})");
        match self.output() {
            LirTy::Bool => format!("((uint64_t){call} & 1)"),
            _ => match self.output().float_kind() {
                Some(FloatTy::F32) => format!("f32_bits({call})"),
                Some(FloatTy::F16) => format!("f16_bits({call})"),
                Some(FloatTy::BF16) => format!("bf16_bits({call})"),
                Some(FloatTy::F64) => format!("f64_bits({call})"),
                None => format!("(uint64_t){call}"),
            },
        }
    }

    fn guard(&self) -> Option<String> {
        // Checked negation (`negTrap`) traps exactly where the
        // mathematical negation leaves the type: `MIN` for a signed
        // type, any non-zero for an unsigned one. Without the guard
        // the harness would call the trap helper there and `llvm.trap`
        // would kill the whole matrix process.
        if let Op::Un(op, LirTy::Int { bits, signed }) = self {
            if *op != "negTrap" {
                return None;
            }
            let condition = if *signed {
                format!("signed_value(x, {bits}) == INT{bits}_MIN")
            } else {
                format!("(x & UINT{bits}_MAX) != 0")
            };
            return Some(format!("        if ({condition}) {{ trap = 1; break; }}\n"));
        }
        let Op::Bin(op, LirTy::Int { bits, signed }) = self else {
            return None;
        };
        // A left shift discards the bits it pushes past the width, in the VM and in
        // `shl` alike (DEVIATIONS D-75), and the cells keep the amount below the
        // width — so there is no overflow for this side to trap on.
        if *op == "bit:Shl" {
            return None;
        }
        let checked = matches!(
            *op,
            "add" | "addChecked" | "sub" | "subChecked" | "mul" | "mulChecked" | "div" | "mod"
        );
        if !checked {
            return None;
        }
        let mut out = String::new();
        if *signed {
            let _ = writeln!(
                out,
                "        int64_t a = signed_value(x, {bits}), b = signed_value(y, {bits});"
            );
        } else {
            let _ = writeln!(
                out,
                "        uint64_t a = x & UINT{bits}_MAX, b = y & UINT{bits}_MAX;"
            );
        }
        let condition = if *signed {
            let min = format!("INT{bits}_MIN");
            let max = format!("INT{bits}_MAX");
            match *op {
                "add" | "addChecked" => format!("(b > 0 && a > {max} - b) || (b < 0 && a < {min} - b)"),
                "sub" | "subChecked" => format!("(b > 0 && a < {min} + b) || (b < 0 && a > {max} + b)"),
                "mul" | "mulChecked" => format!("(a > 0 && ((b > 0 && a > {max} / b) || (b < 0 && b < {min} / a))) || (a < 0 && ((b > 0 && a < {min} / b) || (b < 0 && a < {max} / b)))"),
                "div" => format!("b == 0 || (a == {min} && b == -1)"),
                "mod" => "b == 0".into(),
                _ => return None,
            }
        } else {
            match *op {
                "add" | "addChecked" => format!("a > UINT{bits}_MAX - b"),
                "sub" | "subChecked" => "a < b".into(),
                "mul" | "mulChecked" => format!("a != 0 && b > UINT{bits}_MAX / a"),
                "div" | "mod" => "b == 0".into(),
                _ => return None,
            }
        };
        let _ = writeln!(out, "        if ({condition}) {{ trap = 1; break; }}");
        Some(out)
    }
}

fn c_type(ty: &LirTy) -> &'static str {
    match ty {
        LirTy::Bool => "uint8_t",
        LirTy::Int { bits: 8, .. } => "uint8_t",
        LirTy::Int { bits: 16, .. } => "uint16_t",
        LirTy::Int { bits: 32, .. } => "uint32_t",
        LirTy::Int { bits: 64, .. } => "uint64_t",
        LirTy::Float { kind: FloatTy::F16 } => "_Float16",
        LirTy::Float {
            kind: FloatTy::BF16,
        } => "__bf16",
        LirTy::Float { kind: FloatTy::F32 } => "float",
        LirTy::Float { kind: FloatTy::F64 } => "double",
        _ => unreachable!("matrix native ABI supports only scalar types up to 64 bits"),
    }
}

const C_HEADER: &str = r#"#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static float f32(uint32_t bits) { float f; memcpy(&f, &bits, sizeof f); return f; }
static double f64(uint64_t bits) { double f; memcpy(&f, &bits, sizeof f); return f; }
static uint64_t f32_bits(float f) { uint32_t bits; memcpy(&bits, &f, sizeof bits); return bits; }
static uint64_t f64_bits(double f) { uint64_t bits; memcpy(&bits, &f, sizeof bits); return bits; }
static inline __attribute__((always_inline)) _Float16 f16(uint16_t bits) { _Float16 f; memcpy(&f, &bits, sizeof f); return f; }
static inline __attribute__((always_inline)) uint64_t f16_bits(_Float16 f) { uint16_t bits; memcpy(&bits, &f, sizeof bits); return bits; }
static inline __attribute__((always_inline)) __bf16 bf16(uint16_t bits) { __bf16 f; memcpy(&f, &bits, sizeof f); return f; }
static inline __attribute__((always_inline)) uint64_t bf16_bits(__bf16 f) { uint16_t bits; memcpy(&bits, &f, sizeof bits); return bits; }
static int64_t signed_value(uint64_t x, unsigned bits) {
  if (bits == 64) { int64_t v; memcpy(&v, &x, sizeof v); return v; }
  uint64_t sign = UINT64_C(1) << (bits - 1), mask = (UINT64_C(1) << bits) - 1;
  x &= mask;
  return (x & sign) ? (int64_t)x - (int64_t)(UINT64_C(1) << bits) : (int64_t)x;
}
"#;

fn run_command(command: &mut Command, stage: &str) -> Result<std::process::Output, String> {
    let output = command.output().map_err(|e| format!("{stage}: {e}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let detail = if stderr.trim().is_empty() {
            stdout.trim()
        } else {
            stderr.trim()
        };
        let mut detail: String = detail.chars().rev().take(4000).collect();
        detail = detail.chars().rev().collect();
        return Err(format!("{stage} failed ({}): {detail}", output.status));
    }
    Ok(output)
}

static TEMP_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> std::io::Result<Self> {
        loop {
            let id = TEMP_ID.fetch_add(1, Ordering::Relaxed);
            let path =
                std::env::temp_dir().join(format!("lat-conformance-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e),
            }
        }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn native_float_comparison_ignores_nan_payload_but_not_signed_zero() {
        let op = Op::Un("fneg", LirTy::float(FloatTy::F64));
        assert!(op.same(
            &NativeValue::Value(0x7ff8_0000_0000_0000),
            &NativeValue::Value(0xfff8_0000_0000_0001)
        ));
        assert!(!op.same(
            &NativeValue::Value(0),
            &NativeValue::Value(0x8000_0000_0000_0000)
        ));
        let op = Op::Un("fneg", LirTy::float(FloatTy::F32));
        assert!(op.same(
            &NativeValue::Value(0x7fc0_0000),
            &NativeValue::Value(0xffc0_0001)
        ));
        assert!(!op.same(&NativeValue::Value(0), &NativeValue::Value(0x8000_0000)));
    }

    #[test]
    fn signalling_nan_edge_keeps_its_width_specific_bits() {
        let edge = f64::from_bits(0x7ff0_0000_0000_0001);
        assert_eq!(float_bits(edge, FloatTy::F64), 0x7ff0_0000_0000_0001);
        assert_eq!(float_bits(edge, FloatTy::F32), 0x7f80_0001);
        assert_eq!(float_bits(edge, FloatTy::F16), 0x7c01);
        assert_eq!(float_bits(edge, FloatTy::BF16), 0x7f81);
    }

    #[test]
    fn native_integer_abi_sign_extends_only_when_requested() {
        let signed = Op::Bin("add", LirTy::int(8, true));
        let unsigned = Op::Bin("add", LirTy::int(8, false));
        assert!(signed.same(&NativeValue::Value(u64::MAX), &NativeValue::Value(255)));
        assert_eq!(signed.show(&NativeValue::Value(255)), "-1");
        assert_eq!(unsigned.show(&NativeValue::Value(255)), "255");
    }

    #[test]
    fn native_mismatch_marks_the_original_case() {
        let mut native = Native::default();
        native.record(
            0,
            Op::Un("fneg", LirTy::float(FloatTy::F64)),
            0,
            0,
            Some(&Value::float(-0.0)),
        );
        let mut cases = vec![Case {
            family: "fneg",
            ty: "f64".into(),
            operands: vec!["0.0".into()],
            expected: "-0.0".into(),
            actual: "-0.0".into(),
            ok: true,
        }];
        assert_eq!(native.compare(&mut cases, &[NativeValue::Value(0)]), 1);
        assert!(!cases[0].ok);
        assert!(cases[0].actual.contains("LLVM 0.0 (fneg f64)"));
    }
}
