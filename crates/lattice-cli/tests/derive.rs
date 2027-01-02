//! `#[derive(...)]` (SPEC §12.2).
//!
//! The closed derive family is validated with `E2008` subcodes, never with the
//! generic attribute error `E1002`. Derived impls are ordinary items: the
//! accepted forms must pass the full checker, and misuse must produce the
//! specific subcode the specification names.
//!
//! Scope of this file: the generators that exist in this build (`Clone`,
//! `Eq`, `Ord`, `Default`) and the rejections that keep the others honest.
//! The derived and scalar trait operations are also executed through the VM,
//! so a successful check cannot hide a missing primitive runtime symbol.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-derive-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn check(name: &str, src: &str) -> (i32, String) {
    let p = scratch(name, src);
    let o = lat(&["check", p.to_str().unwrap()]);
    (
        o.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&o.stdout).to_string(),
    )
}

fn run_vm(name: &str, src: &str) -> (i32, String) {
    let p = scratch(name, src);
    let o = lat(&["run", p.to_str().unwrap(), "--entry", "main"]);
    let mut output = String::from_utf8_lossy(&o.stdout).to_string();
    output.push_str(&String::from_utf8_lossy(&o.stderr));
    (o.status.code().unwrap_or(-1), output)
}

fn assert_vm(name: &str, src: &str, expected: &str) {
    let (code, out) = check(name, src);
    assert_eq!(code, 0, "{out}");
    let (code, out) = run_vm(name, src);
    assert_eq!(code, 0, "{out}");
    assert_eq!(out.trim(), expected, "{out}");
}

fn run_native(name: &str, src: &str) -> i64 {
    let p = scratch(name, src);
    let exe = p.with_extension("native");
    let o = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm",
        "-o",
        exe.to_str().unwrap(),
    ]);
    assert_eq!(
        o.status.code(),
        Some(0),
        "native build failed: {}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    let out = Command::new(&exe).output().expect("run native program");
    out.status.code().unwrap_or(-1) as i64
}

#[test]
fn derived_clone_eq_ord_default_on_a_struct_check_clean() {
    let (code, out) = check(
        "struct_ok",
        "#[derive(Clone, Eq, Ord, Default)]\n\
         struct P {\n    x: i64,\n    y: i64,\n}\n\n\
         fn main() -> i64 {\n    let p = P { x: 1, y: 2 };\n    let q = p.clone();\n    \
         let d = P::default();\n    if q == p { 0 } else { 1 }\n}\n",
    );
    assert_eq!(code, 0, "{out}");
}

#[test]
fn derived_eq_ord_clone_on_an_enum_check_clean() {
    let (code, out) = check(
        "enum_ok",
        "#[derive(Clone, Eq, Ord)]\n\
         pub enum Shape {\n    Dot,\n    Pair(i64, i64),\n}\n\n\
         fn main() -> i64 {\n    let s = Shape::Pair(1, 2);\n    let t = Shape::Pair(1, 2);\n    \
         if t.eq(&s) { 0 } else { 1 }\n}\n",
    );
    assert_eq!(code, 0, "{out}");
}

#[test]
fn unknown_derive_name_is_e2008_not_e1002() {
    let (code, out) = check(
        "unknown",
        "#[derive(Frobnicate)]\nstruct K {\n    x: i64,\n}\n\nfn main() -> i64 { 0 }\n",
    );
    assert_ne!(code, 0);
    assert!(out.contains("E2008/DERIVE_UNKNOWN"), "{out}");
    assert!(!out.contains("E1002"), "{out}");
}

#[test]
fn duplicate_derive_is_rejected() {
    let (code, out) = check(
        "dup",
        "#[derive(Clone, Clone)]\nstruct H {\n    x: i64,\n}\n\nfn main() -> i64 { 0 }\n",
    );
    assert_ne!(code, 0);
    assert!(out.contains("E2008/DERIVE_DUPLICATE"), "{out}");
}

#[test]
fn derive_on_a_function_is_a_placement_error() {
    let (code, out) = check(
        "placement",
        "#[derive(Clone)]\nfn nope() -> i64 {\n    0\n}\n\nfn main() -> i64 { 0 }\n",
    );
    assert_ne!(code, 0);
    assert!(out.contains("E2008/DERIVE_PLACEMENT"), "{out}");
}

#[test]
fn float_field_rejects_eq_ord_and_hash_at_any_depth() {
    for trait_name in ["Eq", "Ord", "Hash"] {
        let (code, out) = check(
            &format!("float_{trait_name}"),
            &format!(
                "#[derive({trait_name})]\nstruct F {{\n    x: Option[f64],\n}}\n\nfn main() -> i64 {{ 0 }}\n"
            ),
        );
        assert_ne!(code, 0);
        assert!(out.contains("E2008/DERIVE_FLOAT_FIELD"), "{out}");
    }
}

#[test]
fn closed_debug_generator_is_not_silently_ignored() {
    // A derived impl is a real checked item, not a silently dropped name.  Use
    // a concrete formatter so this also exercises the generated traversal.
    assert_vm(
        "debug",
        "pub struct Formatter { text: &str }\n\
         pub enum FmtErr { OutOfMemory, InvalidValue }\n\
         #[derive(Debug)]\npub struct G { x: i64 }\n\n\
         pub fn main() -> u64 {\n\
           let g = G { x: 7 };\n\
           let mut f = Formatter { text: \"\" };\n\
           let r = g.fmt_debug(&mut f);\n\
           match r { Ok(()) => f.text.len(), Err(_) => 0u64 }\n\
         }\n",
        "10",
    );
}

#[test]
fn unknown_and_inert_field_options_are_rejected() {
    for (name, attribute, expected) in [
        ("unknown-ser-option", "#[ser(bogus)]", "SER_OPTION_UNKNOWN"),
        ("unknown-dbg-option", "#[dbg(bogus)]", "SER_OPTION_UNKNOWN"),
        (
            "optionless-ser",
            "#[ser(skip)]",
            "DERIVE_OPTION_WITHOUT_DERIVE",
        ),
        (
            "optionless-dbg",
            "#[dbg(redacted)]",
            "DERIVE_OPTION_WITHOUT_DERIVE",
        ),
    ] {
        let (code, out) = check(
            name,
            &format!(
                "#[derive(Clone)]\npub struct S {{ {attribute} x: i64 }}\npub fn main() -> i64 {{ 0 }}\n"
            ),
        );
        assert_ne!(code, 0, "{out}");
        assert!(out.contains(expected), "{out}");
        assert!(!out.contains("E1002"), "{out}");
    }
}

#[test]
fn transparent_arity_is_rejected_for_structs_and_variants() {
    for (name, source) in [
        (
            "transparent-struct",
            "#[derive(Serialize)]\npub struct S { #[ser(transparent)] x: i64, y: i64 }\npub fn main() -> i64 { 0 }\n",
        ),
        (
            "transparent-variant",
            "#[derive(Serialize)]\npub enum E { #[ser(transparent)] A(i64, i64), B }\npub fn main() -> i64 { 0 }\n",
        ),
    ] {
        let (code, out) = check(name, source);
        assert_ne!(code, 0, "{out}");
        assert!(out.contains("TRANSPARENT_ARITY"), "{out}");
        assert!(!out.contains("DERIVE_OPTION_WITHOUT_DERIVE"), "{out}");
        assert!(!out.contains("E1002"), "{out}");
    }

    // A one-field transparent declaration is valid and must not be rejected
    // merely because it is a struct (or a tuple variant).
    for (name, source) in [
        (
            "transparent-valid-struct",
            "#[derive(Serialize)]\npub struct S { #[ser(transparent)] x: i64 }\npub fn main() -> i64 { 0 }\n",
        ),
        (
            "transparent-valid-variant",
            "#[derive(Serialize)]\npub enum E { #[ser(transparent)] A(i64), B }\npub fn main() -> i64 { 0 }\n",
        ),
    ] {
        let (code, out) = check(name, source);
        assert_eq!(code, 0, "{out}");
        assert!(!out.contains("E2008"), "{out}");
    }
}

#[test]
fn misplaced_derive_and_inert_default_are_rejected() {
    for (name, source, expected) in [
        (
            "field-derive",
            "pub struct S { #[derive(Clone)] x: i64 }\npub fn main() -> i64 { 0 }\n",
            "DERIVE_PLACEMENT",
        ),
        (
            "variant-derive",
            "pub enum E { #[derive(Clone)] A }\npub fn main() -> i64 { 0 }\n",
            "DERIVE_PLACEMENT",
        ),
        (
            "module-derive",
            "#[derive(Clone)]\nmod inner { pub struct S { x: i64 } }\npub fn main() -> i64 { 0 }\n",
            "DERIVE_PLACEMENT",
        ),
        (
            "default-without-derive",
            "pub enum E { #[default] A, B }\npub fn main() -> i64 { 0 }\n",
            "DERIVE_PLACEMENT",
        ),
        (
            "empty-derive",
            "#[derive()]\npub struct S { x: i64 }\npub fn main() -> i64 { 0 }\n",
            "DERIVE_UNKNOWN",
        ),
        (
            "duplicate-default",
            "#[derive(Default)]\npub enum E { #[default] #[default] A, B }\npub fn main() -> i64 { 0 }\n",
            "DERIVE_DUPLICATE",
        ),
    ] {
        let (code, out) = check(name, source);
        assert_ne!(code, 0, "{out}");
        assert!(out.contains(expected), "{out}");
        assert!(!out.contains("E1002"), "{out}");
    }
}

#[test]
fn derive_family_attributes_on_parameters_and_extern_fns_are_rejected() {
    for (name, source) in [
        (
            "parameter-ser",
            "pub fn f(#[ser(skip)] x: i64) -> i64 { x }\npub fn main() -> i64 { 0 }\n",
        ),
        (
            "parameter-derive",
            "pub fn f(#[derive(Clone)] x: i64) -> i64 { x }\npub fn main() -> i64 { 0 }\n",
        ),
        (
            "parameter-default",
            "pub fn f(#[default] x: i64) -> i64 { x }\npub fn main() -> i64 { 0 }\n",
        ),
        (
            "trait-parameter-ser",
            "pub trait T { fn f(#[ser(skip)] x: i64) -> i64; }\npub fn main() -> i64 { 0 }\n",
        ),
        (
            "extern-fn-derive",
            "#[bind(lib = \"none\", header = \"none\", cap = \"sql\")]\nextern \"C\" { #[derive(Clone)] fn f(x: i64) -> i64; }\npub fn main() -> i64 { 0 }\n",
        ),
        (
            "trait-fn-derive",
            "pub trait T { #[derive(Clone)] fn f() -> i64; }\npub fn main() -> i64 { 0 }\n",
        ),
        (
            "trait-type-ser",
            "pub trait T { #[ser(skip)] type X; }\npub fn main() -> i64 { 0 }\n",
        ),
        (
            "impl-fn-derive",
            "pub struct S { x: i64 }\nimpl S { #[derive(Clone)] fn f() -> i64 { 0 } }\npub fn main() -> i64 { 0 }\n",
        ),
        (
            "impl-type-default",
            "pub struct S { x: i64 }\nimpl S { #[default] type X = i64; }\npub fn main() -> i64 { 0 }\n",
        ),
    ] {
        let (code, out) = check(name, source);
        assert_ne!(code, 0, "{out}");
        assert!(out.contains("DERIVE_PLACEMENT"), "{out}");
        assert!(!out.contains("E1002"), "{out}");
    }
}

#[test]
fn type_level_ser_options_have_their_own_schema_diagnostics() {
    for (name, attribute, source, expected) in [
        (
            "rename-all",
            "#[ser(rename_all = \"snake_case\")]",
            "pub struct S { x: i64 }\npub fn main() -> i64 { 0 }\n",
            "DERIVE_OPTION_WITHOUT_DERIVE",
        ),
        (
            "rename-all-fields",
            "#[ser(rename_all_fields = \"snake_case\")]",
            "pub enum E { A { x: i64 } }\npub fn main() -> i64 { 0 }\n",
            "DERIVE_OPTION_WITHOUT_DERIVE",
        ),
        (
            "rename-all-invalid",
            "#[ser(rename_all = \"bogus\")]",
            "pub struct S { x: i64 }\npub fn main() -> i64 { 0 }\n",
            "SER_OPTION_UNKNOWN",
        ),
    ] {
        let (code, out) = check(name, &format!("{attribute}\n{source}"));
        assert_ne!(code, 0, "{out}");
        assert!(out.contains(expected), "{out}");
        assert!(!out.contains("DERIVE_PLACEMENT"), "{out}");
    }
}

#[test]
fn ser_on_a_type_is_a_placement_error() {
    let (code, out) = check(
        "ser_placement",
        "#[ser(skip)]\nstruct S {\n    x: i64,\n}\n\nfn main() -> i64 { 0 }\n",
    );
    assert_ne!(code, 0);
    assert!(out.contains("E2008/DERIVE_PLACEMENT"), "{out}");
}

#[test]
fn derived_struct_trait_operations_execute_in_the_vm() {
    assert_vm(
        "struct_vm",
        "#[derive(Clone, Eq, Ord, Default)]\n\
         pub struct P { x: i64, y: i64 }\n\n\
         pub fn main() -> i64 {\n\
           let p = P { x: 4, y: 7 };\n\
           let q = p.clone();\n\
           let d = P::default();\n\
           let e = q.eq(&p);\n\
           let o = q.cmp(&p);\n\
           let same = match o { Ordering::Equal => true, _ => false };\n\
           d.x + d.y + if e && same { q.x + q.y } else { 0 }\n\
         }\n",
        "11",
    );
}

#[test]
fn derived_enum_trait_operations_execute_in_the_vm() {
    assert_vm(
        "enum_vm",
        "#[derive(Clone, Eq, Ord)]\n\
         pub enum Shape { Dot, Pair(i64, i64) }\n\n\
         pub fn main() -> i64 {\n\
           let s = Shape::Pair(3, 4);\n\
           let t = s.clone();\n\
           let e = t.eq(&s);\n\
           let o = t.cmp(&s);\n\
           let same = match o { Ordering::Equal => true, _ => false };\n\
           let dot = Shape::Dot.eq(&Shape::Dot);\n\
           if e && same && dot { 5 } else { 0 }\n\
         }\n",
        "5",
    );
}

#[test]
fn scalar_trait_operations_and_default_execute_in_the_vm() {
    assert_vm(
        "scalar_vm",
        "pub fn main() -> i64 {\n\
           let x = 8i64;\n\
           let y = x.clone();\n\
           let e = x.eq(&y);\n\
           let o = x.cmp(&y);\n\
           let same = match o { Ordering::Equal => true, _ => false };\n\
           let d: i64 = Default::default();\n\
           y + d + if e && same { 1i64 } else { 0i64 }\n\
         }\n",
        "9",
    );
}

#[test]
fn char_default_uses_the_four_byte_scalar_representation() {
    assert_vm(
        "char_default_vm",
        "#[derive(Default)]\n\
         pub struct C { c: char }\n\n\
         pub fn main() -> i64 {\n\
           let c = C::default();\n\
           if c.c == '\\0' { 1 } else { 0 }\n\
         }\n",
        "1",
    );
}

#[test]
fn trait_default_dispatches_to_the_expected_impl() {
    assert_vm(
        "default_dispatch_vm",
        "pub struct Inner { x: i64 }\n\
         impl Default for Inner {\n\
           fn default() -> Inner { Inner { x: 7 } }\n\
         }\n\
         #[derive(Default)]\n\
         pub struct Outer { inner: Inner, y: i64 }\n\n\
         pub fn main() -> i64 {\n\
           let o = Outer::default();\n\
           let i: Inner = Default::default();\n\
           o.inner.x + i.x + o.y\n\
         }\n",
        "14",
    );
}

#[test]
fn derived_clone_uses_copy_for_a_plain_copy_field() {
    assert_vm(
        "copy_field_clone_vm",
        "pub struct Inner { x: i64 }\n\
         #[derive(Clone)]\n\
         pub struct Outer { inner: Inner, y: i64 }\n\n\
         pub fn main() -> i64 {\n\
           let a = Outer { inner: Inner { x: 2 }, y: 3 };\n\
           let b = a.clone();\n\
           b.inner.x + b.y\n\
         }\n",
        "5",
    );
}

#[test]
fn derived_free_handles_copy_fields_and_named_enum_payloads() {
    assert_vm(
        "free_struct_vm",
        "#[derive(Free)]\n\
         pub struct H { x: i64, c: char }\n\n\
         pub fn main() -> u64 eff() cost(time <= 8, work <= 8, mem = 0) {\n\
           let h = H { x: 2, c: 'A' };\n\
           h.free();\n\
           0\n\
         }\n",
        "0",
    );
    assert_vm(
        "free_named_enum_vm",
        "#[derive(Free)]\n\
         pub enum E { Empty, Pair { x: i64, c: char } }\n\n\
         pub fn main() -> u64 eff() cost(time <= 8, work <= 8, mem = 0) {\n\
           let e = E::Pair { x: 2, c: 'A' };\n\
           e.free();\n\
           0\n\
         }\n",
        "0",
    );
}

#[test]
fn derived_free_rejects_a_non_copy_field_without_free() {
    let (code, out) = check(
        "free_missing_field_impl",
        "pub struct Inner { x: own StringBuf[16] }\n\
         #[derive(Free)]\n\
         pub struct Outer { inner: Inner }\n\n\
         pub fn main() -> u64 { 0 }\n",
    );
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("unknown method `Inner::free`"), "{out}");
}

#[test]
fn enum_default_uses_the_single_default_unit_variant() {
    assert_vm(
        "enum_default_vm",
        "#[derive(Default)]\n\
         pub enum E { #[default] Empty, Pair(i64) }\n\n\
         pub fn main() -> i64 {\n\
           let e: E = Default::default();\n\
           match e { E::Empty => 1, E::Pair(_) => 0 }\n\
         }\n",
        "1",
    );
}

#[test]
fn enum_default_rejects_missing_multiple_or_payload_defaults() {
    for (name, declaration) in [
        ("default_missing", "Empty, Pair(i64)"),
        ("default_multiple", "#[default] Empty, #[default] Other"),
        ("default_payload", "#[default] Pair(i64)"),
    ] {
        let (code, out) = check(
            name,
            &format!(
                "#[derive(Default)]\npub enum E {{ {declaration} }}\npub fn main() -> i64 {{ 0 }}\n"
            ),
        );
        assert_ne!(code, 0, "{out}");
        assert!(out.contains("E2008/DEFAULT_VARIANT"), "{out}");
    }
}

#[test]
fn named_variant_payloads_construct_match_and_derive() {
    assert_vm(
        "named_variant_vm",
        "#[derive(Clone, Eq, Ord)]\n\
         pub enum E { Empty, Pair { left: i64, right: i64 } }\n\n\
         pub fn main() -> i64 {\n\
           let e = E::Pair { left: 3, right: 4 };\n\
           let f = e.clone();\n\
           let same = f.eq(&e);\n\
           if same {\n\
             match f { E::Pair { left, right } => left + right, E::Empty => 0 }\n\
           } else { 0 }\n\
         }\n",
        "7",
    );
}

#[test]
fn const_generic_derives_are_monomorphised_and_execute() {
    assert_vm(
        "const_generic_derive",
        "#[derive(Clone)]\n\
         pub struct A[const N: u64] { a: Arr[u8, N] }\n\n\
         pub fn main() -> i64 {\n\
           let x: A[4] = A { a: Arr::from_static(\"abcd\") };\n\
           let y = x.clone();\n\
           y.a[0] as i64\n\
         }\n",
        "97",
    );
}

/// §12.2 lists `Serialize`/`Deserialize` as part of the closed family, so the
/// generators must be exercised end to end: a nested struct has to build the
/// same schema the executor reads, and the `try` form has to infer the
/// result-only generic `T` of `json::from_json` from the binding's type.
#[test]
fn derived_serialize_and_nested_deserialize_execute() {
    assert_vm(
        "round_trip",
        "use std::ser::json;\n\
         \n\
         #[derive(Serialize, Deserialize)]\n\
         pub struct Inner { a: u64 }\n\
         \n\
         #[derive(Serialize, Deserialize)]\n\
         pub struct Outer { i: Inner, b: bool }\n\
         \n\
         pub fn round(o: &Outer) -> Result[u64, json::JsonError] {\n\
           let text = try json::to_json(o) else |e| { return Err(e); };\n\
           let back: Outer = try json::from_json(text.as_str()) else |e| { text.free(); return Err(e); };\n\
           text.free();\n\
           Ok(back.i.a)\n\
         }\n\
         \n\
         pub fn main() -> i64 {\n\
           let o = Outer { i: Inner { a: 7 }, b: true };\n\
           let r = round(&o);\n\
           match r { Ok(v) => v as i64, Err(e) => -1 }\n\
         }\n",
        "7",
    );
}

/// The JSON and binary formats report a `JsonError`/`BinaryError` variant, not a
/// trap. Each malformed case below pins the classification the decoder relies
/// on, so a change in message wording cannot silently recategorise a failure.
#[test]
fn malformed_json_input_maps_to_its_declared_error_kind() {
    // 1 BufferFull, 2 InvalidValue, 3 DepthLimit, 4 MissingField,
    // 5 DuplicateField, 6 UnknownVariant, 7 InvalidType, 8 UnexpectedEnd,
    // 9 TrailingBytes. 0 is the success path.
    let cases = [
        ("{\"a\":1}", "0"),
        ("{\"a\":1", "8"),
        ("{\"a\":}", "8"),
        ("", "8"),
        ("{\"a\":1,}", "8"),
        ("{\"a\" 1}", "8"),
        ("{\"a\":1 \"b\":2}", "8"),
        ("{\"a\":\"x\"}", "7"),
        ("{\"a\":[1,2]}", "7"),
        ("{\"a\":1}x", "9"),
        ("{\"a\":1}{}", "9"),
        ("{\"b\":1}", "4"),
        ("{\"a\":1,\"a\":2}", "5"),
        ("nope", "2"),
        ("{\"a\":tru}", "2"),
        ("{\"a\":999999999999999999999999}", "2"),
        ("{\"a\":\"\\q\"}", "2"),
        ("[\"", "8"),
    ];
    for (input, want) in cases {
        let src = format!(
            "use std::ser::json;\n\
             #[derive(Deserialize)]\n\
             pub struct P {{ a: u64 }}\n\
             pub fn kind(e: json::JsonError) -> i64 {{\n\
               match e {{\n\
                 json::JsonError::BufferFull => 1,\n\
                 json::JsonError::InvalidValue => 2,\n\
                 json::JsonError::DepthLimit => 3,\n\
                 json::JsonError::MissingField => 4,\n\
                 json::JsonError::DuplicateField => 5,\n\
                 json::JsonError::UnknownVariant => 6,\n\
                 json::JsonError::InvalidType => 7,\n\
                 json::JsonError::UnexpectedEnd => 8,\n\
                 json::JsonError::TrailingBytes => 9,\n\
               }}\n\
             }}\n\
             pub fn main() -> i64 {{\n\
               let r: Result[P, json::JsonError] = json::from_json({:?});\n\
               match r {{ Ok(v) => 0, Err(e) => kind(e) }}\n\
             }}\n",
            input
        );
        let (code, out) = run_vm("json_error_kind", &src);
        assert_eq!(code, 0, "{input:?}: {out}");
        assert_eq!(out.trim(), want, "{input:?}: {out}");
    }
}

/// A derived `Default` for a generic struct lowers `Default::default()` once,
/// with `T` still open, and the field's scalar impl is an intrinsic rather than
/// a runtime symbol. The instance must therefore be closed into the zero value,
/// not into a call to `u64::default`.
#[test]
fn generic_default_closes_at_its_scalar_instance() {
    assert_vm(
        "generic_default_vm",
        "#[derive(Default)]\n\
         pub struct P[T] { x: T, y: bool, z: f64 }\n\
         \n\
         pub fn main() -> i64 {\n\
           let p: P[i64] = P::default();\n\
           if p.x == 0 && !p.y && p.z == 0.0 { 9 } else { 0 }\n\
         }\n",
        "9",
    );
    // A nominal field still dispatches to that type's derived impl.
    assert_vm(
        "generic_default_nominal_vm",
        "#[derive(Default)]\n\
         pub struct Inner { a: u64 }\n\
         #[derive(Default)]\n\
         pub struct Outer { i: Inner }\n\
         \n\
         pub fn main() -> i64 { let o = Outer::default(); o.i.a as i64 + 2 }\n",
        "2",
    );
}

/// A derived `Clone`/`Eq`/`Ord` for a generic type lowers the field operation
/// once, with `T` still open (`T::clone`, `T::eq`, `T::cmp`). At a closed
/// scalar instance those names are lowering intrinsics rather than runtime
/// symbols, so the instance must carry the operation itself: a value copy, a
/// comparison, and the `Ordering` diamond for `cmp`.
#[test]
fn generic_clone_eq_ord_close_at_their_scalar_instances() {
    assert_vm(
        "generic_clone_eq_ord_vm",
        r#"
#[derive(Clone, Eq, Ord)]
pub struct P[T] { x: T }

#[derive(Ord)]
pub struct Pair[T] { a: T, b: i64 }

#[derive(Clone)]
pub enum E[T] { None, One(T) }

#[derive(Clone)]
pub struct F { v: f64 }

fn ord_code(a: i64, b: i64) -> i64 {
    let p = P[i64] { x: a };
    let q = P[i64] { x: b };
    match p.cmp(&q) {
        Ordering::Less => 1,
        Ordering::Equal => 2,
        Ordering::Greater => 3,
    }
}

pub fn main() -> i64 {
    let c = P[i64] { x: 7 }.clone();
    let eq_same = P[i64] { x: 3 }.eq(&P[i64] { x: 3 });
    let eq_diff = P[i64] { x: 3 }.eq(&P[i64] { x: 4 });
    let lt = ord_code(1, 2);
    let same = ord_code(2, 2);
    let gt = ord_code(3, 2);
    // A two-field chain keeps the `cmp` call inside a `match`, not at the tail.
    let pair = Pair[i64] { a: 1, b: 2 }.cmp(&Pair[i64] { a: 1, b: 3 });
    let pair_code = match pair {
        Ordering::Less => 1,
        Ordering::Equal => 2,
        Ordering::Greater => 3,
    };
    let tagged: E[i64] = E::One(5);
    let payload = match tagged.clone() {
        E::None => 0,
        E::One(v) => v,
    };
    let float = F { v: 1.5 }.clone();
    let total = c.x + lt + same + gt + pair_code + payload;
    if eq_same && !eq_diff && float.v == 1.5 { total + 1 } else { total }
}
"#,
        "20",
    );
}

/// A nominal field still dispatches to that type's own derived impls; only the
/// scalar instance is closed in place.
#[test]
fn generic_clone_eq_dispatch_to_a_nominal_field() {
    assert_vm(
        "generic_clone_eq_nominal_vm",
        r#"
#[derive(Clone, Eq)]
pub struct Inner { a: i64 }

#[derive(Clone, Eq)]
pub struct Outer[T] { i: T }

pub fn main() -> i64 {
    let x: Outer[Inner] = Outer { i: Inner { a: 3 } };
    let y = x.clone();
    if y.i.eq(&x.i) { y.i.a } else { 0 }
}
"#,
        "3",
    );
}

/// `Eq`/`Ord` reject f32/f64 fields when the type is declared, but a generic
/// field is still an open parameter there. The law is enforced at the concrete
/// receiver of the derived call, so an `f64` instance cannot acquire an `Eq`
/// that is not reflexive for NaN.
#[test]
fn a_generic_eq_at_a_float_instance_is_rejected() {
    let (code, out) = check(
        "generic_float_eq",
        "#[derive(Eq)]\n\
         pub struct P[T] { x: T }\n\n\
         pub fn main() -> i64 {\n\
           let a = P[f64] { x: 1.0 };\n\
           let b = P[f64] { x: 1.0 };\n\
           if a.eq(&b) { 1 } else { 0 }\n\
         }\n",
    );
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("E2008/DERIVE_FLOAT_FIELD"), "{out}");
    // The scalar receiver's own `eq` is unaffected: it is not a derived impl.
    assert_vm(
        "scalar_float_eq",
        "pub fn main() -> i64 {\n\
           let a = 1.5;\n\
           let b = 1.5;\n\
           if a.eq(&b) { 1 } else { 0 }\n\
         }\n",
        "1",
    );
}

/// `Secret` is not a data-model type (§12.2), so a `#[derive(Serialize)]` that
/// reaches one is rejected once per derived trait — with the `Secret` finding
/// itself, not also a field-level "does not implement Serialize" for every
/// field that mentions the same type.
#[test]
fn a_secret_field_is_reported_once_per_derived_trait() {
    let (code, out) = check(
        "secret_once",
        "#[derive(Serialize, Deserialize)]\n\
         pub struct S { a: Secret[u64], b: Secret[u64] }\n\
         pub fn main() -> i64 { 0 }\n",
    );
    assert_ne!(code, 0, "{out}");
    assert_eq!(out.matches("E2008/DERIVE_SECRET_FIELD").count(), 2, "{out}");
    assert!(!out.contains("DERIVE_NO_SERIALIZE"), "{out}");
    assert!(!out.contains("DERIVE_NO_DESERIALIZE"), "{out}");
}

/// Field-level `#[ser(...)]` options are executed, not merely stored: `skip`
/// leaves the form, `rename` sets the wire name, `default` fills an absent key,
/// and `transparent` drops the wrapper of a one-field struct.
#[test]
fn ser_field_options_execute() {
    assert_vm(
        "ser_field_options",
        "use std::ser::json;\n\
         \n\
         #[derive(Serialize, Deserialize)]\n\
         pub struct S {\n\
           a: i64,\n\
           #[ser(skip)] hidden: i64,\n\
           #[ser(rename = \"y\")] b: i64,\n\
           #[ser(default)] c: i64,\n\
         }\n\
         \n\
         pub fn main() -> i64 {\n\
           let text = try json::to_json(&S { a: 1, hidden: 2, b: 3, c: 4 }) else |e| { return -1; };\n\
           let shape = if text.as_str() == \"{\\\"a\\\":1,\\\"y\\\":3,\\\"c\\\":4}\" { 100000i64 } else { 0i64 };\n\
           text.free();\n\
           let back: S = try json::from_json(\"{\\\"a\\\":5,\\\"y\\\":6}\") else |e| { return -2; };\n\
           shape + back.a * 100 + back.b * 10 + back.c + back.hidden\n\
         }\n",
        "100560",
    );
    assert_vm(
        "ser_transparent_field",
        "use std::ser::json;\n\
         \n\
         #[derive(Serialize, Deserialize)]\n\
         pub struct W { #[ser(transparent)] v: i64 }\n\
         \n\
         pub fn main() -> i64 {\n\
           let text = try json::to_json(&W { v: 5 }) else |e| { return -1; };\n\
           let bare = if text.as_str() == \"5\" { 100i64 } else { 0i64 };\n\
           text.free();\n\
           let back: W = try json::from_json(\"7\") else |e| { return -2; };\n\
           bare + back.v\n\
         }\n",
        "107",
    );
}

/// Type-level `rename_all`/`rename_all_fields` and a variant `rename` reach the
/// wire in both directions, including a struct-variant payload and a unit
/// variant's `null` body.
#[test]
fn ser_type_and_variant_options_execute() {
    assert_vm(
        "ser_type_options",
        "use std::ser::json;\n\
         \n\
         #[ser(rename_all = \"snake_case\", rename_all_fields = \"camelCase\")]\n\
         #[derive(Serialize, Deserialize)]\n\
         pub enum E { FooBar { some_field: i64 }, Baz }\n\
         \n\
         pub fn main() -> i64 {\n\
           let named = try json::to_json(&E::FooBar { some_field: 1 }) else |e| { return -1; };\n\
           let unit = try json::to_json(&E::Baz) else |e| { named.free(); return -2; };\n\
           let text = (if named.as_str() == \"{\\\"foo_bar\\\":{\\\"someField\\\":1}}\" { 10i64 } else { 0i64 })\n\
             + (if unit.as_str() == \"{\\\"baz\\\":null}\" { 1i64 } else { 0i64 });\n\
           named.free();\n\
           unit.free();\n\
           let back: E = try json::from_json(\"{\\\"foo_bar\\\":{\\\"someField\\\":7}}\") else |e| { return -3; };\n\
           text * 1000 + match back { E::FooBar { some_field } => some_field, E::Baz => -4 }\n\
         }\n",
        "11007",
    );
    assert_vm(
        "ser_variant_rename",
        "use std::ser::json;\n\
         \n\
         #[derive(Serialize, Deserialize)]\n\
         pub enum E { A(i64), #[ser(rename = \"other\")] B(i64) }\n\
         \n\
         pub fn main() -> i64 {\n\
           let text = try json::to_json(&E::B(4)) else |e| { return -1; };\n\
           let named = if text.as_str() == \"{\\\"other\\\":[4]}\" { 100i64 } else { 0i64 };\n\
           text.free();\n\
           let back: E = try json::from_json(\"{\\\"other\\\":[9]}\") else |e| { return -2; };\n\
           named + match back { E::A(x) => 100 + x, E::B(x) => x }\n\
         }\n",
        "109",
    );
}

/// `#[ser(skip)]` removes a variant from the form. A writer therefore never
/// emits it, and a reader must not accept it either: the JSON name and the
/// binary index are as unknown as a name that was never declared, rather than
/// silently decoding a field the form does not carry.
#[test]
fn a_skipped_variant_is_unknown_in_both_formats() {
    assert_vm(
        "skipped_variant",
        "use std::ser::json;\n\
         use std::ser::binary;\n\
         \n\
         #[derive(Serialize, Deserialize)]\n\
         pub enum E { A(i64), #[ser(skip)] B(i64) }\n\
         \n\
         #[derive(Serialize)]\n\
         pub enum Writer { A(i64), B(i64) }\n\
         \n\
         #[derive(Deserialize)]\n\
         pub enum Reader { A(i64), #[ser(skip)] B(i64) }\n\
         \n\
         fn json_is_unknown() -> bool {\n\
           let decoded: Result[E, json::JsonError] = json::from_json(\"{\\\"B\\\":[5]}\");\n\
           match decoded {\n\
             Err(json::JsonError::UnknownVariant) => true,\n\
             Err(json::JsonError::MissingField) => false,\n\
             Err(json::JsonError::InvalidValue) => false,\n\
             Err(json::JsonError::InvalidType) => false,\n\
             Err(json::JsonError::DuplicateField) => false,\n\
             Err(json::JsonError::UnexpectedEnd) => false,\n\
             Err(json::JsonError::TrailingBytes) => false,\n\
             Err(json::JsonError::DepthLimit) => false,\n\
             Err(json::JsonError::BufferFull) => false,\n\
             Ok(E::A(_)) => false,\n\
             Ok(E::B(_)) => false,\n\
           }\n\
         }\n\
         \n\
         fn binary_is_unknown() -> bool {\n\
           let bytes = try binary::to_bytes(&Writer::B(5)) else |e| { return false; };\n\
           let decoded = decode(&bytes);\n\
           bytes.free();\n\
           match decoded {\n\
             Err(binary::BinaryError::UnknownVariant) => true,\n\
             Err(binary::BinaryError::MissingField) => false,\n\
             Err(binary::BinaryError::InvalidValue) => false,\n\
             Err(binary::BinaryError::InvalidType) => false,\n\
             Err(binary::BinaryError::DuplicateField) => false,\n\
             Err(binary::BinaryError::UnexpectedEnd) => false,\n\
             Err(binary::BinaryError::TrailingBytes) => false,\n\
             Err(binary::BinaryError::DepthLimit) => false,\n\
             Err(binary::BinaryError::BufferFull) => false,\n\
             Ok(Reader::A(_)) => false,\n\
             Ok(Reader::B(_)) => false,\n\
           }\n\
         }\n\
         \n\
         fn decode(s: &[u8]) -> Result[Reader, binary::BinaryError] {\n\
           binary::from_bytes(s)\n\
         }\n\
         \n\
         pub fn main() -> i64 {\n\
           let json = json_is_unknown();\n\
           let bytes = binary_is_unknown();\n\
           (if json { 10i64 } else { 0i64 }) + (if bytes { 1i64 } else { 0i64 })\n\
         }\n",
        "11",
    );
}

/// A derived `Debug` is executable: `std::fmt::to_string` renders the value
/// through the same schema the JSON format uses, and the shape is the one
/// §12.2 states — `Name { field: <debug> }`, `Variant(payload)`,
/// `Variant { field: … }` and a bare unit variant.
#[test]
fn derived_debug_renders_through_to_string() {
    assert_vm(
        "debug_render",
        "use std::fmt;\n\
         \n\
         #[derive(Debug)]\n\
         pub struct Inner { a: i64 }\n\
         \n\
         #[derive(Debug)]\n\
         pub struct Outer { i: Inner, b: bool }\n\
         \n\
         #[derive(Debug)]\n\
         pub enum E { A(i64), B, C { x: i64 } }\n\
         \n\
         pub fn main() -> i64 {\n\
           let nested = try fmt::to_string(&Outer { i: Inner { a: 1 }, b: true }) else |e| { return -1; };\n\
           let tuple = try fmt::to_string(&E::A(3)) else |e| { nested.free(); return -2; };\n\
           let named = try fmt::to_string(&E::C { x: 4 }) else |e| { nested.free(); tuple.free(); return -3; };\n\
           let unit = try fmt::to_string(&E::B) else |e| { nested.free(); tuple.free(); named.free(); return -4; };\n\
           let code = (if nested.as_str() == \"Outer { i: Inner { a: 1 }, b: true }\" { 1000i64 } else { 0i64 })\n\
             + (if tuple.as_str() == \"A(3)\" { 100i64 } else { 0i64 })\n\
             + (if named.as_str() == \"C { x: 4 }\" { 10i64 } else { 0i64 })\n\
             + (if unit.as_str() == \"B\" { 1i64 } else { 0i64 });\n\
           nested.free();\n\
           tuple.free();\n\
           named.free();\n\
           unit.free();\n\
           code\n\
         }\n",
        "1111",
    );
}

/// `#[dbg(skip)]` omits a field and `#[dbg(redacted)]` prints `<redacted>`
/// without reading it, so neither field's type needs `Debug`.
#[test]
fn dbg_field_options_execute() {
    assert_vm(
        "dbg_options",
        "use std::fmt;\n\
         \n\
         pub struct NoDebug { v: i64 }\n\
         \n\
         #[derive(Debug)]\n\
         pub struct S { a: i64, #[dbg(skip)] n: NoDebug, #[dbg(redacted)] m: NoDebug }\n\
         \n\
         pub fn main() -> i64 {\n\
           let s = S { a: 1, n: NoDebug { v: 2 }, m: NoDebug { v: 3 } };\n\
           let text = try fmt::to_string(&s) else |e| { return -1; };\n\
           let shape = if text.as_str() == \"S { a: 1, m: <redacted> }\" { 1i64 } else { 0i64 };\n\
           text.free();\n\
           shape\n\
         }\n",
        "1",
    );
}

/// `skip`, `rename` and `transparent` are field *and* variant options, but
/// `#[dbg(...)]` describes how a field is rendered and `#[ser(default)]` fills a
/// missing field, so neither has a meaning on a variant: they are placement
/// errors instead of attributes that are stored and then ignored.
#[test]
fn field_only_options_on_variants_are_rejected() {
    for (name, attribute) in [
        ("variant-dbg-skip", "#[dbg(skip)]"),
        ("variant-dbg-redacted", "#[dbg(redacted)]"),
        ("variant-ser-default", "#[ser(default)]"),
    ] {
        let (code, out) = check(
            name,
            &format!(
                "#[derive(Serialize, Deserialize, Debug)]\n\
                 pub enum E {{ A, {attribute} B(i64) }}\n\
                 pub fn main() -> i64 {{ 0 }}\n"
            ),
        );
        assert_ne!(code, 0, "{out}");
        assert!(out.contains("E2008/DERIVE_PLACEMENT"), "{out}");
        assert!(!out.contains("SER_OPTION_UNKNOWN"), "{out}");
        assert!(!out.contains("E1002"), "{out}");
    }

    // The variant options that do have a meaning stay accepted.
    for (name, source) in [
        ("variant-skip", "pub enum E { A(i64), #[ser(skip)] B(i64) }"),
        (
            "variant-rename",
            "pub enum E { A(i64), #[ser(rename = \"other\")] B(i64) }",
        ),
        (
            "variant-transparent",
            "pub enum E { #[ser(transparent)] A(i64) }",
        ),
    ] {
        let (code, out) = check(
            name,
            &format!(
                "#[derive(Serialize, Deserialize)]\n\
                 {source}\n\
                 pub fn main() -> i64 {{ 0 }}\n"
            ),
        );
        assert_eq!(code, 0, "{out}");
    }
}

/// A derived `Hash` is executable: the generated `hash` hands the typed schema
/// to the runtime builtin, which walks the fields in declaration order (an
/// enum's variant index first) and writes the result back into the hasher's
/// state. Equal values hash equal, different values and different variants do
/// not. The hasher is written here because `std` has no `Hasher` yet (D-01);
/// the traversal is the schema builtin, so its `write_*` methods are not the
/// thing being tested.
#[test]
fn derived_hash_executes_over_fields_and_variant_indices() {
    assert_vm(
        "hash_executes",
        "use std::hash::Hasher;\n\
         \n\
         pub struct State { value: u64 }\n\
         \n\
         impl Hasher for State {\n\
           fn write_u64(self: &mut Self, v: u64) eff() cost(time <= 1, work <= 1, mem = 0) { () }\n\
           fn write_i64(self: &mut Self, v: i64) eff() cost(time <= 1, work <= 1, mem = 0) { () }\n\
           fn write_bytes(self: &mut Self, b: &[u8]) eff() cost(time <= 1, work <= 1, mem = 0) { () }\n\
           fn finish(&self) -> u64 eff() cost(time <= 1, work <= 1, mem = 0) { self.value }\n\
         }\n\
         \n\
         #[derive(Hash)]\n\
         pub struct P { a: u64, b: bool }\n\
         \n\
         #[derive(Hash)]\n\
         pub enum E { A(u64), B(u64) }\n\
         \n\
         pub fn main() -> i64 {\n\
           let same = P { a: 7, b: true };\n\
           let mut first_state = State { value: 0 };\n\
           same.hash(&mut first_state);\n\
           let first = first_state.finish();\n\
           \n\
           let mut second_state = State { value: 0 };\n\
           same.hash(&mut second_state);\n\
           let second = second_state.finish();\n\
           \n\
           let different = P { a: 7, b: false };\n\
           let mut third_state = State { value: 0 };\n\
           different.hash(&mut third_state);\n\
           let third = third_state.finish();\n\
           \n\
           let left = E::A(1);\n\
           let mut left_state = State { value: 0 };\n\
           left.hash(&mut left_state);\n\
           let left_hash = left_state.finish();\n\
           \n\
           let right = E::B(1);\n\
           let mut right_state = State { value: 0 };\n\
           right.hash(&mut right_state);\n\
           let right_hash = right_state.finish();\n\
           \n\
           (if first == second { 100i64 } else { 0i64 })\n\
             + (if first != third { 10i64 } else { 0i64 })\n\
             + (if left_hash != right_hash { 1i64 } else { 0i64 })\n\
         }\n",
        "111",
    );
}

/// `#[ser(skip)]` and `#[ser(default)]` are the two ways a `Deserialize` fills a
/// field the input does not carry, so both need `Default` on the field's type:
/// a type without it is `E2008/DERIVE_SKIP_NO_DEFAULT` (SPEC §12.2) at `lat
/// check`, not a `MissingField` surprise at run time. Writing such a field needs
/// no `Default` at all, so `#[derive(Serialize)]` alone stays legal.
#[test]
fn a_skipped_field_without_default_is_rejected() {
    // A skipped field is never read or written, so it needs no data-model trait —
    // only `Default` to stand in for the value the form does not carry.
    let (code, out) = check(
        "skip-no-default",
        "pub struct N { v: i64 }\n\
         #[derive(Serialize, Deserialize)]\n\
         pub struct S { a: i64, #[ser(skip)] n: N }\n\
         pub fn main() -> i64 { 0 }\n",
    );
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("E2008/DERIVE_SKIP_NO_DEFAULT"), "{out}");
    assert!(!out.contains("DERIVE_NO_DESERIALIZE"), "{out}");
    assert!(!out.contains("DERIVE_NO_SERIALIZE"), "{out}");

    // A defaulted field is still read when the input carries it, so `Default` is
    // an addition to the ordinary field obligations, never a replacement.
    let (code, out) = check(
        "default-no-default",
        "pub struct N { v: i64 }\n\
         #[derive(Serialize, Deserialize)]\n\
         pub struct S { a: i64, #[ser(default)] n: N }\n\
         pub fn main() -> i64 { 0 }\n",
    );
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("E2008/DERIVE_SKIP_NO_DEFAULT"), "{out}");
    assert!(out.contains("E2008/DERIVE_NO_DESERIALIZE"), "{out}");

    let (code, out) = check(
        "skip-write-only",
        "pub struct N { v: i64 }\n\
         #[derive(Serialize)]\n\
         pub struct S { a: i64, #[ser(skip)] n: N }\n\
         pub fn main() -> i64 { 0 }\n",
    );
    assert_eq!(code, 0, "{out}");
}

/// An owned `String` field reaches the derive boundary as a heap-object
/// pointer; materialisation must read the `{len, cap, data}` header and hand
/// the walker the text. Before the fix the pointer fell through cloned and
/// every traversal trapped (`lat run` answered -1).
#[test]
fn derived_json_materialises_an_owned_string_field() {
    assert_vm(
        "json-owned-string",
        "use std::ser::json::to_json;\n\
         #[derive(Serialize, Free)]\n\
         pub struct Doc { name: own String, n: u64 }\n\
         pub fn main() -> i64\n\
           eff() cost(time <= 1000000, work <= 1000000, mem <= 1000000)\n\
         {\n\
           let d = Doc { name: String::from_str(\"hi\"), n: 7u64 };\n\
           let r = match to_json(&d) {\n\
             Ok(text) => { let n = text.len(); text.free(); n }\n\
             Err(_) => 0u64,\n\
           };\n\
           d.free();\n\
           if r == 19u64 { 42i64 } else { -1i64 }\n\
         }\n",
        "42",
    );
}

/// The same boundary for derived `Debug` over `std::fmt::to_string`.
#[test]
fn derived_debug_materialises_an_owned_string_field() {
    assert_vm(
        "debug-owned-string",
        "use std::fmt::to_string;\n\
         #[derive(Debug, Free)]\n\
         pub struct Doc { name: own String, n: u64 }\n\
         pub fn main() -> i64\n\
           eff() cost(time <= 1000000, work <= 1000000, mem <= 1000000)\n\
         {\n\
           let d = Doc { name: String::from_str(\"hi\"), n: 7u64 };\n\
           let r = match to_string(&d) {\n\
             Ok(text) => { let n = text.len(); text.free(); n }\n\
             Err(_) => 0u64,\n\
           };\n\
           d.free();\n\
           if r > 0u64 { 42i64 } else { -1i64 }\n\
         }\n",
        "42",
    );
}

/// An owned `Vec[T]` field: scalar elements are packed lanes in the arena
/// block (the side table stays empty), so materialisation must read the
/// header's lane width and decode the block — a table-only read serialised
/// every such vector as `[]`.
#[test]
fn derived_json_materialises_an_owned_vec_field() {
    assert_vm(
        "json-owned-vec",
        "use std::ser::json::to_json;\n\
         #[derive(Serialize, Free)]\n\
         pub struct Doc { xs: own Vec[u64], n: u64 }\n\
         pub fn main() -> i64\n\
           eff() cost(time <= 1000000, work <= 1000000, mem <= 1000000)\n\
         {\n\
           let mut xs: own Vec[u64] = Vec::new();\n\
           xs.push(1u64);\n\
           xs.push(2u64);\n\
           let d = Doc { xs: xs, n: 7u64 };\n\
           let r = match to_json(&d) {\n\
             Ok(text) => { let n = text.len(); text.free(); n }\n\
             Err(_) => 0u64,\n\
           };\n\
           d.free();\n\
           if r == 18u64 { 42i64 } else { -1i64 }\n\
         }\n",
        "42",
    );
}

/// The derived `Clone` body calls `self.field.clone()` per field, so an
/// owned `String`/`Vec` field needs the intrinsic clone answer. Before it,
/// deriving `Clone` on such a struct was rejected `E1004` at the field.
#[test]
fn derived_clone_copies_owned_string_and_vec_fields() {
    assert_vm(
        "clone-owned-fields",
        "#[derive(Clone, Free)]\n\
         pub struct Doc { name: own String, xs: own Vec[u64], n: u64 }\n\
         pub fn main() -> i64\n\
           eff() cost(time <= 1000000, work <= 1000000, mem <= 1000000)\n\
         {\n\
           let mut xs: own Vec[u64] = Vec::new();\n\
           xs.push(1u64);\n\
           xs.push(2u64);\n\
           let d = Doc { name: String::from_str(\"hi\"), xs: xs, n: 7u64 };\n\
           let c = d.clone();\n\
           let ok = c.name.len() == 2u64 && c.xs.len() == 2u64 && c.n == 7u64;\n\
           c.free();\n\
           d.free();\n\
           if ok { 42i64 } else { -1i64 }\n\
         }\n",
        "42",
    );
}

/// A `Vec[own String]` clone is deep: popping and growing the clone's
/// element leaves the source element untouched (the side-table elements are
/// cloned, not aliased).
#[test]
fn a_vec_of_owned_strings_clones_deeply() {
    assert_vm(
        "clone-vec-string",
        "pub fn main() -> i64\n\
           eff() cost(time <= 1000000, work <= 1000000, mem <= 1000000)\n\
         {\n\
           let mut names: own Vec[own String] = Vec::new();\n\
           names.push(String::from_str(\"ab\"));\n\
           let c = (&names).clone();\n\
           let a = names.pop();\n\
           let b = c.pop();\n\
           let ok = match (a, b) {\n\
             (Some(x), Some(y)) => {\n\
               let mut x = x;\n\
               let mut y = y;\n\
               x.push_str(\"!\");\n\
               let r = x.len() == 3u64 && y.len() == 2u64;\n\
               x.free();\n\
               y.free();\n\
               r\n\
             }\n\
             _ => false,\n\
           };\n\
           names.free();\n\
           c.free();\n\
           if ok { 42i64 } else { -1i64 }\n\
         }\n",
        "42",
    );
}

/// The same clones on the native leg: the C runtime spells the copies
/// (`lat_str_clone`, `lat_vec_clone`), and agreement there is the point of
/// the pair of executors.
#[test]
fn derived_clone_runs_on_the_native_leg() {
    let src = "#[derive(Clone, Free)]\n\
         pub struct Doc { name: own String, xs: own Vec[u64], n: u64 }\n\
         pub fn main() -> i64\n\
           eff() cost(time <= 1000000, work <= 1000000, mem <= 1000000)\n\
         {\n\
           let mut xs: own Vec[u64] = Vec::new();\n\
           xs.push(1u64);\n\
           xs.push(2u64);\n\
           let d = Doc { name: String::from_str(\"hi\"), xs: xs, n: 7u64 };\n\
           let c = d.clone();\n\
           let ok = c.name.len() == 2u64 && c.xs.len() == 2u64 && c.n == 7u64;\n\
           c.free();\n\
           d.free();\n\
           if ok { 42i64 } else { -1i64 }\n\
         }\n";
    assert_eq!(run_native("clone-native", src), 42);
}

/// A vector of nominal elements cannot clone through the runtime: the
/// element's clone is program glue (DEVIATIONS D-01.2), so the refusal is a
/// named diagnostic at check time, never a runtime trap.
#[test]
fn cloning_a_vec_of_nominal_elements_is_refused() {
    let (code, out) = check(
        "clone-nominal-vec",
        "#[derive(Free)]\n\
         pub struct Item { name: own String }\n\
         pub fn main() -> i64\n\
           eff() cost(time <= 1000000, work <= 1000000, mem <= 1000000)\n\
         {\n\
           let mut items: own Vec[Item] = Vec::new();\n\
           items.push(Item { name: String::from_str(\"x\") });\n\
           let c = (&items).clone();\n\
           c.free();\n\
           items.free();\n\
           42i64\n\
         }\n",
    );
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("VEC_ELEMENT"), "{out}");
    assert!(out.contains("cannot clone"), "{out}");
}
