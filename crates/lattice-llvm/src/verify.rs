//! Structural verification of emitted IR (§11.2).
//!
//! `opt -passes=verify` is authoritative, and the driver runs it whenever the
//! toolchain is present. This module is the *local* check that runs unconditionally:
//! it catches the mistakes an emitter makes — an operand used before it is defined,
//! a block without a terminator, a stray brace — without needing LLVM installed.

/// A structural problem in an IR module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrError {
    pub line: usize,
    pub message: String,
}

impl IrError {
    fn new(line: usize, message: impl Into<String>) -> IrError {
        IrError {
            line,
            message: message.into(),
        }
    }
}

fn is_terminator(line: &str) -> bool {
    line.starts_with("ret ")
        || line == "ret void"
        || line.starts_with("br ")
        || line == "unreachable"
        || line.starts_with("switch ")
        || line.starts_with("call void @llvm.trap")
        || line.starts_with("resume ")
}

/// Check a whole module.
pub fn verify_ir(ir: &str) -> Result<(), Vec<IrError>> {
    let mut errors = Vec::new();
    let mut depth = 0i32;
    let mut in_function = false;
    let mut defined: Vec<String> = Vec::new();
    let mut block_has_terminator = true; // the `define` line opens a block
    let mut block_line = 0usize;
    let mut seen_functions: Vec<String> = Vec::new();

    for (i, raw) in ir.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with(';') {
            continue;
        }
        let long = raw.starts_with(' ');
        if line.starts_with("define ") {
            if in_function {
                errors.push(IrError::new(i + 1, "nested function definition"));
            }
            in_function = true;
            depth = 1;
            defined.clear();
            block_has_terminator = true;
            if let Some(at) = line.find('@') {
                let function_name: String =
                    line[at + 1..].split('(').next().unwrap_or("").to_string();
                if seen_functions.contains(&function_name) {
                    errors.push(IrError::new(
                        i + 1,
                        format!("duplicate definition of @{function_name}"),
                    ));
                }
                seen_functions.push(function_name);
            }
            // Parameter names are defined for the whole body.
            if let (Some(open), Some(close)) = (line.find('('), line.rfind(')')) {
                for p in line[open + 1..close].split(',') {
                    if let Some(pct) = p.find('%') {
                        defined.push(p[pct + 1..].trim().to_string());
                    }
                }
            }
            // A one-line `define … { ret … }` form.
            if line.ends_with('}') {
                in_function = false;
                depth = 0;
            }
            continue;
        }
        if in_function {
            if line == "}" {
                depth -= 1;
                if !block_has_terminator {
                    errors.push(IrError::new(
                        block_line,
                        "block ends without a terminator instruction",
                    ));
                }
                if depth == 0 {
                    in_function = false;
                }
                continue;
            }
            if line.ends_with(':') {
                // A new block: the previous one must have been terminated.
                if !block_has_terminator {
                    errors.push(IrError::new(
                        block_line,
                        "block ends without a terminator instruction",
                    ));
                }
                block_has_terminator = false;
                block_line = i + 1;
                continue;
            }
            // Operands: everything of the form `%name` must already be defined,
            // except the value this line defines.
            let defines = line.find(" = ").map(|eq| {
                let lhs = &line[..eq];
                lhs.trim().trim_start_matches('%').to_string()
            });
            for (pos, _) in line.match_indices('%') {
                let rest = &line[pos + 1..];
                let end = rest
                    .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
                    .unwrap_or(rest.len());
                let name = &rest[..end];
                if name.is_empty() {
                    continue;
                }
                if Some(name.to_string()) == defines {
                    continue;
                }
                if !defined.iter().any(|d| d == name) {
                    errors.push(IrError::new(
                        i + 1,
                        format!("use of undefined value %{name}"),
                    ));
                }
            }
            if let Some(d) = defines {
                defined.push(d);
            }
            if is_terminator(line) {
                block_has_terminator = true;
            }
            let _ = long;
        } else if !(line.starts_with("declare ")
            || line.starts_with("target ")
            || line.starts_with("attributes ")
            || line.starts_with("source_filename ")
            || line.starts_with('!')
            || line.starts_with("module asm"))
        {
            errors.push(IrError::new(i + 1, format!("unexpected line: {line}")));
        }
    }
    if in_function {
        errors.push(IrError::new(
            ir.lines().count(),
            "unterminated function body",
        ));
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_well_formed_module_passes() {
        let ir = "\
; comment
define i64 @lat_f(i64 %v0) {
R0:
  %v1 = add i64 %v0, 1
  ret i64 %v1
}

declare i64 @lat_rt_call(i64)
";
        assert_eq!(verify_ir(ir), Ok(()));
    }

    #[test]
    fn a_use_before_definition_is_caught() {
        let ir = "define i64 @f(i64 %v0) {\nR0:\n  ret i64 %v9\n}\n";
        let errs = verify_ir(ir).expect_err("undefined value");
        assert!(errs[0].message.contains("%v9"));
    }

    #[test]
    fn a_block_without_a_terminator_is_caught() {
        let ir = "define void @f() {\nR0:\n  %a = add i64 0, 0\nR1:\n  ret void\n}\n";
        let errs = verify_ir(ir).expect_err("missing terminator");
        assert!(errs[0].message.contains("terminator"));
    }

    #[test]
    fn an_unbalanced_brace_is_caught() {
        let ir = "define void @f() {\nR0:\n  ret void\n";
        assert!(verify_ir(ir).is_err());
    }

    #[test]
    fn duplicate_definitions_are_caught() {
        let ir = "define void @f() {\nR0:\n  ret void\n}\ndefine void @f() {\nR0:\n  ret void\n}\n";
        let errs = verify_ir(ir).expect_err("duplicate");
        assert!(errs[0].message.contains("duplicate"));
    }

    #[test]
    fn garbage_outside_a_function_is_caught() {
        assert!(verify_ir("hello world\n").is_err());
    }
}
