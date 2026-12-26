//! D-28: which layer loses a parameter.
//!
//! The report of D-28 was "`arr[i]` does not compile", measured from the outside:
//! `lat build --target llvm` fails in clang. That symptom says nothing about
//! *where* the information is lost, and the first three candidate answers are all
//! plausible. So the five programs in `corpus/d28/` are read at each layer:
//!
//! * **Core** — `lat view --human`, the function type lowering produced;
//! * **LIR** — `lat view --lir`, what §11.1 erasure kept: this is where a
//!   `Fin`/`Nat` parameter is dropped, and the layer the IR cannot show;
//! * **LLVM IR** — `lat build --target llvm-ir`, what the backend received.
//!
//! What the matrix then says is that erasure was occurrence-blind: `Fin[2]` used
//! as an *index* was erased like a capability, and the erased index operand was
//! silently replaced by value 0 — the array's own base pointer — so the module
//! indexed an array by its address and clang rejected `mul i64 %v0, 8` with
//! `%v0: ptr`. The element type was also lost one layer earlier: `arr[i]` on an
//! `own Arr[u64, 2]` took its element from a `u8` fallback, producing `load i8`
//! with stride 1. Both are fixed; the rows below pin where each layer stands now,
//! including the rows that are still broken for reasons outside D-28 (`len()` of
//! a constant, a struct field, a const generic) — those have their own entries
//! and their expected failure is asserted, not hidden.

use std::path::Path;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn corpus(name: &str) -> String {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    root.join("corpus/d28")
        .join(name)
        .to_string_lossy()
        .into_owned()
}

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn out(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn err(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).to_string()
}

/// The single line `lat view --human` prints for `name`.
fn core_line(file: &str, name: &str) -> String {
    let o = lat(&["view", &corpus(file), "--human"]);
    assert_eq!(o.status.code(), Some(0), "{}", err(&o));
    out(&o)
        .lines()
        .find(|l| l.starts_with(&format!("fn {name}(")))
        .unwrap_or_else(|| panic!("no core line for {name} in {file}:\n{}", out(&o)))
        .to_string()
}

/// The single line `lat view --lir` prints for `name`.
fn lir_line(file: &str, name: &str) -> String {
    let o = lat(&["view", &corpus(file), "--lir"]);
    assert_eq!(o.status.code(), Some(0), "{}", err(&o));
    out(&o)
        .lines()
        .find(|l| l.starts_with(&format!("fn {name}(")))
        .unwrap_or_else(|| panic!("no LIR line for {name} in {file}:\n{}", out(&o)))
        .to_string()
}

/// `lat build --target llvm-ir` for `file`: `Ok(ir)` or `Err(diagnostic)`.
fn llvm_ir(file: &str) -> Result<String, String> {
    let stem = file
        .rsplit('/')
        .next()
        .unwrap_or(file)
        .trim_end_matches(".lat");
    let p = std::env::temp_dir().join(format!("lat-d28-{}-{stem}.ll", std::process::id()));
    let o = lat(&[
        "build",
        &corpus(file),
        "--target",
        "llvm-ir",
        "-o",
        p.to_str().unwrap(),
    ]);
    if o.status.code() == Some(0) {
        Ok(std::fs::read_to_string(&p).expect("read IR"))
    } else {
        // Diagnostics are printed by `report` to stdout, so quote both.
        Err(format!("{}{}", out(&o), err(&o)))
    }
}

/// The `define` line of a module, which is the function's signature in the
/// backend — the third layer.
fn define_line(ir: &str) -> String {
    ir.lines()
        .find(|l| l.starts_with("define "))
        .expect("a define line")
        .to_string()
}

/// The five-case matrix, Layer 1 and Layer 2.
///
/// `Core` is what lowering produced (`lat view --human`); `LIR` is what erasure
/// kept. For `Fin` the two differ, and *that* difference is D-28: it used to
/// differ in the wrong direction.
#[test]
fn the_matrix_reads_the_same_at_the_core_and_lir_layers() {
    let rows: &[(&str, &str, &str, &str, &str)] = &[
        // file, fn, core fragment, LIR fragment, what it pins
        (
            "fin_index.lat",
            "at",
            "i: Fin[...]",
            "fn at(%0: &[u64; 2], %1: u64) -> u64",
            "a Fin used as an index keeps its u64 representation (§4.1)",
        ),
        (
            "fin_proof_only.lat",
            "head",
            "i: Fin[...]",
            "fn head(%0: &[u64; 2]) -> u64",
            "a Fin used only in a proof still erases",
        ),
        (
            "const_len.lat",
            "first",
            "fn first(a: &Arr[...]) -> u64",
            "E5006/LIR_INVALID",
            "D-30: an unresolved const generic must be rejected, not lowered to [u64; 0]",
        ),
        (
            "len_const.lat",
            "len4",
            "fn len4(a: &Arr[...]) -> u64",
            "fn len4(%0: &[u64; 4]) -> u64",
            "length is in the type, so no length parameter exists",
        ),
        (
            "fin_field.lat",
            "get",
            "fn get(s: Slot) -> u64",
            "fn get(%0: Slot) -> u64",
            "a struct-typed parameter is carried as one opaque word (D-41); field access is D-31",
        ),
    ];
    for (file, name, core, lir, why) in rows {
        let c = core_line(file, name);
        assert!(c.contains(core), "{file}: core line `{c}` lacks `{core}`");
        if *lir == "E5006/LIR_INVALID" {
            let o = lat(&["view", &corpus(file), "--lir"]);
            assert_eq!(o.status.code(), Some(1), "{}{}", out(&o), err(&o));
            let text = format!("{}{}", out(&o), err(&o));
            assert!(text.contains(lir), "{file}: expected {lir}, got {text}");
            continue;
        }
        let l = lir_line(file, name);
        assert!(
            l.starts_with(lir),
            "{file}: LIR line `{l}` should start with `{lir}` ({why})"
        );
    }
}

/// Layer 3, and the two halves of the fix that are visible there.
#[test]
fn the_backend_gets_a_machine_index_and_a_scalar_element() {
    let ir = llvm_ir("fin_index.lat").expect("Fin-as-index now compiles to IR");
    let def = define_line(&ir);
    assert_eq!(
        def, "define i64 @lat_at(ptr %v0, i64 %v1) {",
        "the Fin parameter is an i64 argument, not a missing one"
    );
    // The stride is the element size of the array, so an `u64` element is 8
    // bytes — `load i8` with stride 1 was the element type falling back to `u8`.
    assert!(
        ir.contains("mul i64 %v1, 8"),
        "the index is scaled by the element size:\n{ir}"
    );
    assert!(
        ir.contains("load i64, ptr %addr2, align 8"),
        "an `u64` element loads as i64:\n{ir}"
    );
    // The bug's fingerprint: the array's own base pointer used as the index.
    assert!(
        !ir.contains("mul i64 %v0, 8"),
        "the base pointer must not be the index:\n{ir}"
    );

    // The proof-only case still erases: occurrence-based, not "keep Fin".
    let proof = llvm_ir("fin_proof_only.lat").expect("proof-only Fin compiles");
    assert_eq!(
        define_line(&proof),
        "define i64 @lat_head(ptr %v0) {",
        "a Fin that nothing observes at runtime is not an argument"
    );
}

/// The rows outside D-28 keep an explicit, checked status.
///
/// This prevents a green D-28 row from hiding a regression in constant
/// lengths, struct fields, or typed aggregate updates.
#[test]
fn the_rows_outside_d28_have_explicit_status() {
    // A statically sized array's `len()` is folded from its type. Do not
    // accept a runtime length-field load or an unresolved allocation symbol.
    let len_ir = llvm_ir("len_const.lat").expect("constant array length folds");
    assert!(
        !len_ir.contains("load ptr") && !len_ir.contains("@lat_alloc_len"),
        "D-32 len() still reads a runtime length field:\n{len_ir}"
    );
    assert!(
        len_ir.contains("add i64 4, 0") || len_ir.contains("ret i64 4"),
        "D-32 len() did not fold to 4:\n{len_ir}"
    );
    // D-47 resolves struct fields by declaration. The former `Slot::base`
    // symbol is gone; a `Fin` field still loads as `ptr` instead of `i64`.
    // Native entry for this struct parameter remains open (D-31), rather than
    // the former undefined field-call symbol.
    match llvm_ir("fin_field.lat") {
        Ok(ir) => assert!(
            ir.contains("getelementptr inbounds i8, ptr %v0, i64 0")
                && ir.contains("getelementptr inbounds i8, ptr %v0, i64 8")
                && !ir.contains("@lat_Slot__base"),
            "D-47 field offsets should be emitted without an undeclared call:\n{ir}"
        ),
        Err(d) => assert!(d.contains("E5005"), "unexpected diagnostic: {d}"),
    }
    // §14.1's `arr.set` is a typed consuming write now, not an undeclared
    // `i64` call. The direct stores are the observable ABI fix.
    let swap_ir = llvm_ir("../suite1_4/swap.lat").expect("typed array updates compile");
    assert!(
        !swap_ir.contains("@lat_Arr__set") && swap_ir.contains("store i64"),
        "D-29 typed update regression:\n{swap_ir}"
    );
}
