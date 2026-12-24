//! The build driver: emit, verify, and (when the toolchain is there) compile
//! (§11.2). A missing toolchain is `E5005/BACKEND` — never a VM fallback.

use crate::emit::{emit_module, EmitOptions};
use crate::toolchain::{ToolKind, Toolchain};
use crate::verify::verify_ir;
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::Span;
use lattice_lir::lir::LirProgram;
use std::process::Command;

/// What to build.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildTarget {
    /// `.ll` text only: no external tool needed.
    LlvmIr,
    /// A native executable (requires clang).
    Exe,
    /// A static archive (requires clang + ar).
    StaticLib,
    /// A shared library (requires clang).
    SharedLib,
    /// A freestanding object plus a C11 header (requires clang).
    FreestandingObj,
}

impl BuildTarget {
    pub fn needs_toolchain(self) -> bool {
        !matches!(self, BuildTarget::LlvmIr)
    }
    pub fn name(self) -> &'static str {
        match self {
            BuildTarget::LlvmIr => "llvm-ir",
            BuildTarget::Exe => "exe",
            BuildTarget::StaticLib => "a",
            BuildTarget::SharedLib => "so",
            BuildTarget::FreestandingObj => "o",
        }
    }
}

/// What a successful build produced.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Artifacts {
    pub ir: String,
    /// The path written, when a toolchain ran.
    pub output: Option<String>,
    /// The `opt -passes=verify` transcript, when `opt` was present.
    pub opt_verified: bool,
}

fn backend_error(msg: impl Into<String>) -> Diagnostic {
    Diagnostic::new(ErrorCode::Backend, Span::dummy(), msg).with_subcode("BACKEND")
}

impl Artifacts {
    /// The C11 header for `#[export]` functions (§11.2).
    pub fn header(program: &LirProgram) -> String {
        program.exports.header()
    }
}

/// Build a program.
pub fn build(
    program: &LirProgram,
    opts: &EmitOptions,
    target: BuildTarget,
    toolchain: &Toolchain,
    out: &str,
) -> Result<Artifacts, Diagnostic> {
    let ir = emit_module(program, opts);
    if std::env::var("LAT_DUMP_IR").is_ok() {
        eprintln!("{}", ir);
    }
    if let Err(errs) = verify_ir(&ir) {
        return Err(backend_error(format!(
            "emitted IR failed structural verification: {} (line {})",
            errs[0].message, errs[0].line
        ))
        .with_subcode("IR_INVALID"));
    }
    if !target.needs_toolchain() {
        std::fs::write(out, &ir)
            .map_err(|e| backend_error(format!("cannot write `{out}`: {e}")))?;
        return Ok(Artifacts {
            ir,
            output: Some(out.to_string()),
            opt_verified: false,
        });
    }

    let clang = toolchain.require(ToolKind::Clang)?;
    let ll_path = format!("{out}.ll");
    std::fs::write(&ll_path, &ir)
        .map_err(|e| backend_error(format!("cannot write `{ll_path}`: {e}")))?;

    // `opt -passes=verify` first, when `opt` exists: it is the authoritative check.
    let mut opt_verified = false;
    if let Ok(opt) = toolchain.require(ToolKind::Opt) {
        let status = Command::new(opt)
            .arg("-passes=verify")
            .arg("-disable-output")
            .arg(&ll_path)
            .output()
            .map_err(|e| backend_error(format!("cannot run opt: {e}")))?;
        if !status.status.success() {
            return Err(backend_error(format!(
                "opt -passes=verify rejected the module: {}",
                String::from_utf8_lossy(&status.stderr).trim()
            ))
            .with_subcode("IR_INVALID"));
        }
        opt_verified = true;
    }

    let mut cmd = Command::new(clang);
    match target {
        BuildTarget::Exe => {
            cmd.arg(&ll_path).arg("-o").arg(out);
        }
        BuildTarget::FreestandingObj => {
            cmd.arg("--target=none-none-eabi")
                .arg("-ffreestanding")
                .arg("-c")
                .arg(&ll_path)
                .arg("-o")
                .arg(out);
        }
        BuildTarget::StaticLib | BuildTarget::SharedLib => {
            cmd.arg("-shared").arg(&ll_path).arg("-o").arg(out);
        }
        BuildTarget::LlvmIr => {}
    }
    let out_res = cmd
        .output()
        .map_err(|e| backend_error(format!("cannot run clang: {e}")))?;
    if !out_res.status.success() {
        return Err(backend_error(format!(
            "clang failed: {}",
            String::from_utf8_lossy(&out_res.stderr).trim()
        ))
        .with_subcode("CLANG"));
    }
    Ok(Artifacts {
        ir,
        output: Some(out.to_string()),
        opt_verified,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use lattice_ast::Hash;
    use lattice_lir::lir::{LirFn, LirRegion, LirTerm, LirTy};

    fn program() -> LirProgram {
        LirProgram {
            functions: vec![LirFn {
                name: "answer".into(),
                core_hash: Hash::zero(),
                hash: Hash::zero(),
                params: Vec::new(),
                rets: vec![LirTy::int(64, true)],
                entry: 0,
                regions: vec![LirRegion {
                    id: 0,
                    label: "entry".into(),
                    params: Vec::new(),
                    instrs: vec![lattice_lir::lir::LirInstr::Const(
                        lattice_ast::core::LitVal::Int(42),
                        LirTy::int(64, true),
                    )],
                    results: vec![Some(1)],
                    term: LirTerm::Ret(vec![1]),
                }],
                is_poll: false,
                state_slots: Vec::new(),
                calls: Vec::new(),
            }],
            exports: Default::default(),
        }
    }

    fn empty_toolchain() -> Toolchain {
        Toolchain {
            clang: None,
            opt: None,
            llc: None,
            triple: None,
        }
    }

    #[test]
    fn llvm_ir_needs_no_toolchain() {
        let dir = std::env::temp_dir().join("lat_llvm_test_ir");
        std::fs::create_dir_all(&dir).expect("temp dir");
        let out = dir.join("answer.ll");
        let _ = std::fs::remove_file(&out);
        let a = build(
            &program(),
            &EmitOptions::default(),
            BuildTarget::LlvmIr,
            &empty_toolchain(),
            out.to_str().expect("path"),
        )
        .expect("ir only");
        assert!(!a.opt_verified);
        assert!(a.ir.contains("@lat_answer"));
        let _ = std::fs::remove_file(&out);
    }

    #[test]
    fn native_builds_without_a_toolchain_are_e5005() {
        let dir = std::env::temp_dir().join("lat_llvm_test_exe");
        std::fs::create_dir_all(&dir).expect("temp dir");
        let out = dir.join("answer");
        let d = build(
            &program(),
            &EmitOptions::default(),
            BuildTarget::Exe,
            &empty_toolchain(),
            out.to_str().expect("path"),
        )
        .expect_err("no clang");
        assert_eq!(d.code, ErrorCode::Backend);
        assert_eq!(d.code.code(), "E5005");
        assert!(!matches!(
            build(
                &program(),
                &EmitOptions::default(),
                BuildTarget::Exe,
                &empty_toolchain(),
                out.to_str().unwrap()
            ),
            Ok(_)
        ));
        let _ = std::fs::remove_file(format!("{}.ll", out.display()));
    }

    #[test]
    fn emitted_ir_passes_local_verification() {
        let ir = emit_module(&program(), &EmitOptions::default());
        assert!(verify_ir(&ir).is_ok(), "{:?}", verify_ir(&ir));
    }

    #[test]
    fn headers_are_generated_from_the_export_table() {
        let mut p = program();
        p.exports
            .add_trampoline("sqlite3_step", 64, LirTy::int(32, true));
        let header = Artifacts::header(&p);
        assert!(header.contains("lat_sqlite3_step_safe"));
    }
}
