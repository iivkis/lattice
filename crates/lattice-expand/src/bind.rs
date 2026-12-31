//! `extern "C"` bind blocks: role derivation and header preflight (SPEC §7.2).
//!
//! Roles are derived from types and the header prototype, not from per-function
//! directives. The return-slot order is canonical: slot 0 is the C return value,
//! then `#[out]` parameters in parameter order, then pass-through `own` returns
//! in parameter order. `clang -fsyntax-only` validates the surface when a C
//! compiler is present; `lat build` runs it unconditionally.

use crate::types::{head_name, TypeTable};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::{ExternBlock, ExternFn, Type, TypeKind};
use lattice_ast::Span;
use lattice_core::{check_ffi_boundary_with, FfiBoundaryCert, FfiSlot, FfiSlotKind};
use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;
use std::sync::OnceLock;

/// C scalar widths for the supported 64-bit targets (§7.2).
fn c_alias_width(name: &str) -> Option<u32> {
    Some(match name {
        "c_int" => 32,
        "c_uint" => 32,
        "c_long" | "c_ulong" | "c_size_t" | "c_ssize_t" => 64,
        _ => return None,
    })
}

/// A logical library name must not look like a path or a shared object.
fn validate_lib_name(lib: &str) -> Result<(), Diagnostic> {
    let bad = lib.contains('/')
        || lib.contains('\\')
        || lib.ends_with(".so")
        || lib.ends_with(".dylib")
        || lib.ends_with(".dll")
        || lib.ends_with(".a");
    if bad {
        Err(Diagnostic::new(
            ErrorCode::FfiBoundary,
            Span::dummy(),
            format!("`lib = \"{lib}\"` must be a logical name, not a path or file name"),
        )
        .with_subcode("FFI_BOUNDARY"))
    } else {
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub struct BindBlock {
    pub lib: String,
    pub header: Option<String>,
    pub cap: Option<String>,
    pub funs: Vec<BindFn>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct BindFn {
    pub name: String,
    pub symbol: String,
    pub params: Vec<BindParam>,
    pub rets: Vec<(Option<String>, Type)>,
    pub blocking: bool,
    pub nonblocking: bool,
    pub replayable: bool,
    pub accepts_secret: bool,
    pub eff: Vec<String>,
    pub cost: Vec<(String, String)>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct BindParam {
    pub name: String,
    pub ty: Type,
    pub out: bool,
    pub attr_only: bool,
    pub attrs: Vec<String>,
    pub span: Span,
}

impl BindParam {
    pub fn span(&self) -> Span {
        self.span
    }
}

impl BindFn {
    /// The canonical return-slot list, with roles derived from the declaration.
    pub fn slots(&self, table: &TypeTable) -> Result<Vec<FfiSlot>, Diagnostic> {
        let mut slots = Vec::new();
        // Slot 0: the C return value.
        let c_ret = self
            .rets
            .first()
            .map(|(_, t)| t.clone())
            .unwrap_or_else(|| Type::unit(self.span));
        slots.push(FfiSlot {
            name: "c_ret".into(),
            kind: FfiSlotKind::CReturn,
            cabi: table.holds(&c_ret, "CAbi"),
        });
        // Out parameters are `&mut Option[T]` by construction (§7.2), and the
        // boundary admits exactly the nullable pointer forms `boundary_cabi`
        // enumerates. Asking the derived predicate alone here classified
        // `#[out] db: &mut Option[SqliteDb]` as not-CAbi while the same type on
        // the input side passed — which is why §14.10 could not be certified
        // once its module-level binds were collected (D-08).
        for p in self.params.iter().filter(|p| p.out) {
            slots.push(FfiSlot {
                name: p.name.clone(),
                kind: FfiSlotKind::Out,
                cabi: boundary_cabi(&p.ty, table, self.accepts_secret),
            });
        }
        // Input parameters cross the ABI boundary by value, so each must be a
        // C-ABI-clean representation (§7.2). This is checked here rather than in
        // the TCB certificate, whose slot list describes return slots only.
        for p in &self.params {
            if p.attr_only || p.out || is_own(&p.ty) {
                continue;
            }
            if !boundary_cabi(&p.ty, table, self.accepts_secret) {
                return Err(Diagnostic::new(
                    ErrorCode::NotPodCabi,
                    p.span(),
                    format!("bind parameter `{}` is not CAbi (E2003)", p.name),
                )
                .with_subcode("NOT_CABI"));
            }
        }
        let mut own_params: Vec<&BindParam> = self
            .params
            .iter()
            .filter(|p| is_own(&p.ty) && !p.out)
            .collect();
        own_params.sort_by_key(|p| p.name.clone());
        for p in own_params {
            let returned = self
                .rets
                .iter()
                .any(|(_, t)| head_name(t) == head_name(&p.ty));
            if returned {
                slots.push(FfiSlot {
                    name: p.name.clone(),
                    kind: FfiSlotKind::PassThrough,
                    cabi: boundary_cabi(&p.ty, table, self.accepts_secret),
                });
            }
        }
        Ok(slots)
    }
}

/// Whether a type may cross the C boundary (§7.2). Beyond the derived `CAbi`
/// predicate the boundary admits nullable pointer forms (`Option[&CStr]`,
/// `Option[own T]`, …) and, only under `#[accepts_secret]`, `Secret[T]` whose
/// payload is itself CAbi.
fn boundary_cabi(ty: &Type, table: &TypeTable, accepts_secret: bool) -> bool {
    let head = head_name(ty);
    if head == "Secret" {
        if !accepts_secret {
            return false;
        }
        return crate::types::type_args(ty)
            .first()
            .map(|a| match a {
                lattice_ast::surface::TypeArg::Type(inner) => {
                    boundary_cabi(inner, table, accepts_secret)
                }
                _ => false,
            })
            .unwrap_or(false);
    }
    if head == "Option" {
        return crate::types::type_args(ty)
            .first()
            .map(|a| match a {
                lattice_ast::surface::TypeArg::Type(inner) => nullable_ok(inner, table),
                _ => false,
            })
            .unwrap_or(false);
    }
    if table.foreign.contains_key(&head) {
        // A `#[foreign(c_type = "…")]` type *is* its C representation — that is
        // what the attribute declares, and the §7.2 preflight is what compares
        // it with the header. Asking the derived `CAbi` predicate alone said
        // "not CAbi" for `own SqliteStmt`, so §14.10's pass-through slots could
        // never be certified (D-08).
        return true;
    }
    table.holds(ty, "CAbi")
}

/// The pointee of a nullable pointer slot.
fn nullable_ok(ty: &Type, table: &TypeTable) -> bool {
    match &ty.kind {
        TypeKind::Borrow { inner, .. } => {
            matches!(inner.kind, TypeKind::Path { .. }) || table.holds(ty, "CAbi")
        }
        TypeKind::Own(inner) => {
            head_name(inner) == "CStr" || table.foreign.contains_key(&head_name(inner))
        }
        TypeKind::Path { .. } => {
            let h = head_name(ty);
            h == "CStr" || h == "Ptr" || table.foreign.contains_key(&h) || table.holds(ty, "CAbi")
        }
        _ => false,
    }
}

fn is_own(ty: &Type) -> bool {
    matches!(ty.kind, TypeKind::Own(_))
}

/// Parse the bind blocks of a module.
pub fn collect_blocks(
    items: &[lattice_ast::surface::Item],
    _table: &TypeTable,
    out: &mut Vec<Diagnostic>,
) -> Vec<BindBlock> {
    fn walk(
        items: &[lattice_ast::surface::Item],
        pkg: &TypeTable,
        out: &mut Vec<Diagnostic>,
        blocks: &mut Vec<BindBlock>,
    ) {
        for item in items {
            match &item.kind {
                lattice_ast::surface::ItemKind::Extern(b) => {
                    if let Some(blk) = block_of(b, &item.attrs, pkg, out) {
                        blocks.push(blk);
                    }
                }
                // A bind in a submodule is still a bind (D-105): the table
                // executors read must not stop at the module boundary.
                lattice_ast::surface::ItemKind::Mod(m) => {
                    if let Some(inner) = &m.items {
                        walk(inner, pkg, out, blocks);
                    }
                }
                _ => {}
            }
        }
    }
    let mut blocks = Vec::new();
    walk(items, _table, out, &mut blocks);
    blocks
}

fn block_of(
    b: &ExternBlock,
    item_attrs: &[lattice_ast::surface::Attr],
    _table: &TypeTable,
    out: &mut Vec<Diagnostic>,
) -> Option<BindBlock> {
    let bind_attr = item_attrs
        .iter()
        .chain(b.attrs.iter())
        .find(|a| a.name() == "bind");
    let (lib, header, cap) = match bind_attr {
        Some(a) => (
            a.string_arg("lib").unwrap_or("none").to_string(),
            a.string_arg("header").map(|s| s.to_string()),
            a.string_arg("cap").map(|s| s.to_string()),
        ),
        None => {
            out.push(
                Diagnostic::new(
                    ErrorCode::FfiBoundary,
                    b.span,
                    "`extern \"C\"` block requires `#[bind(lib = …, header = …)]`",
                )
                .with_subcode("FFI_BOUNDARY"),
            );
            return None;
        }
    };
    if let Err(d) = validate_lib_name(&lib) {
        out.push(d);
        return None;
    }
    if header.is_none() && lib != "none" {
        out.push(
            Diagnostic::new(
                ErrorCode::HeaderMismatch,
                b.span,
                "bind block declares a library but no `header = \"…\"` (use header = \"none\" only under --freestanding)",
            )
            .with_subcode("HEADER_MISMATCH"),
        );
    }
    let mut funs = Vec::new();
    for f in &b.items {
        let blocking = f.attrs.iter().any(|a| a.name() == "blocking");
        let nonblocking = f.attrs.iter().any(|a| a.name() == "nonblocking");
        let replayable = f.attrs.iter().any(|a| a.name() == "replayable");
        let accepts_secret = f.attrs.iter().any(|a| a.name() == "accepts_secret");
        let symbol = f
            .attrs
            .iter()
            .find(|a| a.name() == "symbol")
            .and_then(|a| a.string_arg("symbol"))
            .map(|s| s.to_string())
            .unwrap_or_else(|| f.name.name.clone());
        let params = f
            .params
            .iter()
            .map(|p| {
                let out_attr = p.has_attr("out");
                let attr_only = matches!(p.kind, lattice_ast::surface::ParamKind::AttrOnly(_));
                BindParam {
                    name: p
                        .named()
                        .map(|n| n.name.clone())
                        .unwrap_or_else(|| "#attr".into()),
                    ty: p.ty().cloned().unwrap_or_else(|| Type::unit(p.span)),
                    out: out_attr,
                    attr_only,
                    attrs: p.attrs.iter().map(|a| a.name().to_string()).collect(),
                    span: p.span,
                }
            })
            .collect::<Vec<_>>();
        let rets = f
            .ret
            .as_ref()
            .map(|r| {
                r.components
                    .iter()
                    .map(|c| (c.name.as_ref().map(|n| n.name.clone()), c.ty.clone()))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        let eff: Vec<String> = f
            .clauses
            .eff
            .as_ref()
            .map(|e| e.caps.iter().map(|c| c.name.clone()).collect())
            .unwrap_or_default();
        let cost = f
            .clauses
            .cost
            .iter()
            .map(|c| (format!("{:?}", c.dim).to_lowercase(), String::new()))
            .collect::<Vec<_>>();
        let bf = BindFn {
            name: f.name.name.clone(),
            symbol,
            params,
            rets,
            blocking,
            nonblocking,
            replayable,
            accepts_secret,
            eff,
            cost,
            span: f.span,
        };
        // `#[blocking]` binds require cost(time >= 100, work >= 100) (§7.2.4)
        if bf.blocking {
            check_blocking_cost(f, out);
        }
        funs.push(bf);
    }
    Some(BindBlock {
        lib,
        header,
        cap,
        funs,
        span: b.span,
    })
}

fn check_blocking_cost(f: &ExternFn, out: &mut Vec<Diagnostic>) {
    let mut has_time = false;
    let mut has_work = false;
    for c in &f.clauses.cost {
        use lattice_ast::surface::CostDim;
        match c.dim {
            CostDim::Time => has_time = true,
            CostDim::Work => has_work = true,
            _ => {}
        }
    }
    if !(has_time && has_work) {
        out.push(
            Diagnostic::new(
                ErrorCode::Shim,
                f.span,
                "a `#[blocking]` bind must declare `cost(time >= 100, work >= 100)`",
            )
            .with_subcode("BLOCKING_COST"),
        );
    }
}

impl BindBlock {
    /// Check every function's boundary certificate against the TCB.
    ///
    /// `header` is the preflight's *answer*. Only `Validated` marks a
    /// certificate as header-checked. `Rejected` and `Unavailable` leave it
    /// unvalidated and stay silent about the header, because the caller has a
    /// better diagnostic for the same fact (`E5003` with clang's output, or the
    /// "cannot answer here" exit code) — and repeating it as a boundary error
    /// would read like a defect in the program (D-08).
    pub fn certificates(
        &self,
        table: &TypeTable,
        header: &HeaderCheck,
        out: &mut Vec<Diagnostic>,
    ) -> Vec<(String, FfiBoundaryCert)> {
        let (header_checked, header_hash) = match header {
            HeaderCheck::Validated { unit_hash } => (true, Some(unit_hash.clone())),
            _ => (false, None),
        };
        // `NotRequested` keeps the pre-D-08 rule inside the TCB: a certificate
        // nobody validated is refused. When the preflight was asked and could
        // not answer, the gate is the caller's job.
        let require_header = matches!(header, HeaderCheck::NotRequested);
        let mut certs = Vec::new();
        for f in &self.funs {
            match f.slots(table) {
                Ok(slots) => {
                    let cert = FfiBoundaryCert {
                        symbol: f.symbol.clone(),
                        slots,
                        header_checked,
                        header_hash: header_hash.clone(),
                    };
                    if let Err(e) = check_ffi_boundary_with(&cert, require_header) {
                        out.push(
                            Diagnostic::new(
                                ErrorCode::NotPodCabi,
                                f.span,
                                format!("bind `{}` boundary is not C-ABI clean: {e}", f.name),
                            )
                            .with_subcode("NOT_CABI"),
                        );
                    }
                    certs.push((f.name.clone(), cert));
                }
                Err(d) => out.push(d),
            }
        }
        certs
    }
}

/// Result of the `clang -fsyntax-only` preflight.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Preflight {
    /// No answer is possible here: `clang` is not installed, or the one that is
    /// installed cannot produce a verdict about a one-line valid program (a
    /// corrupted cache, a full disk, a wrapper that mishandles
    /// `-fsyntax-only`). Its output says why. A verdict from such a toolchain
    /// would blame the program for the environment (D-08).
    Unavailable {
        reason: String,
    },
    /// `clang` ran and could not find the header the block declares
    /// (`fatal error: 'x.h' file not found`). That is an unanswered question,
    /// not a mismatch: §16 items 11–13 ask for the binds to be checked against
    /// the *real* header, so the fix is to install it, not to edit the program
    /// (D-02, D-08).
    NoHeader {
        header: String,
    },
    Passed {
        unit_hash: String,
    },
    Failed {
        output: String,
    },
}

/// What the §7.2 preflight *answered* for one block.
///
/// The boundary certificate is marked from this answer, never from the request
/// to run the preflight: "we asked" is not evidence that anyone replied, and a
/// flag that stands in for an answer is exactly the failure mode D-08 recorded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HeaderCheck {
    /// Nobody asked (library callers, `header = "none"`, unit tests).
    NotRequested,
    /// `clang` accepted the generated unit: the prototypes match the header.
    Validated { unit_hash: String },
    /// `clang` rejected it; the reason travels as `Preflight::Failed`.
    Rejected,
    /// The question has no answer here: no `clang`, or no header it can see.
    Unavailable,
}

impl HeaderCheck {
    /// The answer a preflight result represents.
    pub fn of(result: &Preflight) -> HeaderCheck {
        match result {
            Preflight::Passed { unit_hash } => HeaderCheck::Validated {
                unit_hash: unit_hash.clone(),
            },
            Preflight::Failed { .. } => HeaderCheck::Rejected,
            Preflight::Unavailable { .. } | Preflight::NoHeader { .. } => HeaderCheck::Unavailable,
        }
    }
}

/// `clang`'s own way of saying "there is no such header here".
fn header_missing(output: &str, header: &str) -> bool {
    output.lines().any(|line| {
        line.contains("fatal error")
            && (line.contains("file not found")
                || line.contains("No such file or directory")
                || line.contains(header))
    })
}

/// Does this toolchain produce a verdict about a one-line valid program?
///
/// §7.2 makes `clang -fsyntax-only` the ground truth, and a compiler that cannot
/// even say "this trivial program is fine" (a full disk, a corrupted object
/// cache, a `zig cc` wrapper that mishandles the flag) has said nothing about the
/// bind block. Asked once per process and cached, since every block in a file
/// asks the same question of the same toolchain.
fn toolchain_cannot_answer(clang: &str) -> Option<String> {
    static PROBE: OnceLock<Option<String>> = OnceLock::new();
    PROBE
        .get_or_init(|| {
            let dir = std::env::temp_dir().join(format!("lat-bind-probe-{}", std::process::id()));
            std::fs::create_dir_all(&dir).ok()?;
            let path = dir.join("lat_bind_probe.c");
            std::fs::write(&path, "int main(void) { return 0; }\n").ok()?;
            let out = Command::new(clang)
                .arg("-fsyntax-only")
                .arg(&path)
                .output()
                .ok()?;
            let _ = std::fs::remove_dir_all(&dir);
            if out.status.success() {
                None
            } else {
                Some(String::from_utf8_lossy(&out.stderr).to_string())
            }
        })
        .clone()
}

/// The line of compiler output worth quoting in a diagnostic: the first `error:`,
/// otherwise the first non-empty line, cut so one CEGSS line stays readable.
pub fn first_error_line(output: &str) -> String {
    let line = output
        .lines()
        .find(|l| l.contains("error:"))
        .or_else(|| output.lines().find(|l| !l.trim().is_empty()))
        .unwrap_or("")
        .trim();
    if line.chars().count() > 200 {
        format!("{}…", line.chars().take(200).collect::<String>())
    } else {
        line.to_string()
    }
}

/// Generate the C unit that asserts the declared prototypes and run clang on it.
pub fn preflight(block: &BindBlock, table: &TypeTable, include_dirs: &[String]) -> Preflight {
    let clang = std::env::var("LAT_CLANG").unwrap_or_else(|_| "clang".to_string());
    if Command::new(&clang).arg("--version").output().is_err() {
        return Preflight::Unavailable {
            reason: format!("`{clang}` is not installed"),
        };
    }
    if let Some(output) = toolchain_cannot_answer(&clang) {
        return Preflight::Unavailable {
            reason: format!(
                "`{clang}` cannot check even `int main(void) {{ return 0; }}`: {}",
                first_error_line(&output)
            ),
        };
    }
    let unit = generate_unit(block, table);
    let dir = std::env::temp_dir().join(format!("lat-bind-{}", std::process::id()));
    if std::fs::create_dir_all(&dir).is_err() {
        return Preflight::Unavailable {
            reason: "the temporary directory is not writable".into(),
        };
    }
    let path = dir.join("lat_bind_chk.c");
    if std::fs::write(&path, &unit).is_err() {
        return Preflight::Unavailable {
            reason: "the preflight unit could not be written".into(),
        };
    }
    let mut cmd = Command::new(&clang);
    cmd.arg("-fsyntax-only").arg(&path);
    if let Some(h) = &block.header {
        if h != "none" {
            cmd.arg(format!("-include{h}"));
        }
    }
    for d in include_dirs {
        cmd.arg(format!("-I{d}"));
    }
    match cmd.output() {
        Ok(o) if o.status.success() => Preflight::Passed {
            unit_hash: lattice_ast::hash::hash_str(&unit).hex,
        },
        Ok(o) => {
            let output = String::from_utf8_lossy(&o.stderr).to_string();
            match &block.header {
                Some(h) if h != "none" && header_missing(&output, h) => {
                    Preflight::NoHeader { header: h.clone() }
                }
                _ => Preflight::Failed { output },
            }
        }
        Err(e) => Preflight::Unavailable {
            reason: format!("`{clang}` could not be run: {e}"),
        },
    }
}

/// The generated C unit: a function-pointer assignment per symbol plus
/// `_Static_assert`s for the `#[repr("C")]` types mentioned in the block.
fn generate_unit(block: &BindBlock, table: &TypeTable) -> String {
    let mut s = String::new();
    s.push_str("/* generated by lat: bind preflight (SPEC 7.2) */\n");
    if let Some(h) = &block.header {
        if h != "none" {
            s.push_str(&format!("#include \"{h}\"\n"));
        }
    }
    // The fixed-width spellings `c_type_of` emits must exist even when the
    // declared header does not pull them in itself (D-105: `unistd.h` alone
    // does not guarantee `uint64_t`).
    s.push_str("#include <stdint.h>\n#include <stdbool.h>\n");
    for (name, info) in &table.foreign {
        if info.c_type != "void*" {
            s.push_str(&format!("typedef void* {name}_lat_handle;\n"));
        }
    }
    // A `#[repr("C")]` struct the program binds through (an out-parameter
    // struct like `timespec`) has no C spelling until the unit defines one:
    // forward declarations first (so fields may name sibling structs), then
    // the definitions with the declared fields in declaration order.
    {
        let mut defined: BTreeSet<String> = BTreeSet::new();
        let mut repr_c: Vec<(&String, &crate::types::StructInfo)> = Vec::new();
        for (name, st) in &table.structs {
            if st.repr_c {
                repr_c.push((name, st));
            }
        }
        for (name, st) in &table.qualified_structs {
            if st.repr_c {
                repr_c.push((name, st));
            }
        }
        for (name, _) in &repr_c {
            let bare = name.rsplit("::").next().unwrap_or(name);
            if defined.insert(bare.to_string()) {
                s.push_str(&format!("struct {bare};\n"));
            }
        }
        let mut done: BTreeSet<String> = BTreeSet::new();
        for (name, st) in &repr_c {
            let bare = name.rsplit("::").next().unwrap_or(name);
            if !done.insert(bare.to_string()) {
                continue;
            }
            s.push_str(&format!("struct {bare} {{\n"));
            for (fname, fty) in &st.fields {
                s.push_str(&format!("    {} {};\n", c_type_of(fty, table), fname));
            }
            // The bare spelling `Timespec` is what `c_type_of` emits, so the
            // unit typedefs it once (a header's own `timespec` differs in
            // case and cannot collide).
            s.push_str(&format!("}};\ntypedef struct {bare} {bare};\n"));
        }
    }
    for f in &block.funs {
        let args: Vec<String> = f
            .params
            .iter()
            .filter(|p| !p.attr_only)
            .map(|p| c_type_of(&p.ty, table))
            .collect();
        let ret = f
            .rets
            .first()
            .map(|(_, t)| c_type_of(t, table))
            .unwrap_or_else(|| "void".into());
        s.push_str(&format!(
            "static {ret} (*_lat_chk_{})({}) = &{};\n",
            f.symbol,
            args.join(", "),
            f.symbol
        ));
    }
    let mut emitted: BTreeSet<String> = BTreeSet::new();
    for (name, st) in &table.structs {
        if st.repr_c && emitted.insert(name.clone()) {
            s.push_str(&format!(
                "_Static_assert(sizeof({name}) > 0, \"lat: {name} has no C layout\");\n"
            ));
        }
    }
    // Module declarations too (D-119): the C name is the head spelling,
    // emitted once even when several modules declare that spelling.
    for (name, st) in &table.qualified_structs {
        let bare = name.rsplit("::").next().unwrap_or(name);
        if st.repr_c && emitted.insert(bare.to_string()) {
            s.push_str(&format!(
                "_Static_assert(sizeof({bare}) > 0, \"lat: {bare} has no C layout\");\n"
            ));
        }
    }
    s
}

/// Map a LATTICE type to the C spelling used in the generated unit.
fn c_type_of(ty: &Type, table: &TypeTable) -> String {
    // A borrow crosses as a pointer (D-105): `&mut Timespec` is a
    // `Timespec*` out-parameter, `&i32` a `const int*`. `CStr` is already a
    // pointer spelling, and an inner spelling that ends in `*` (an `Arr`
    // degrading to `void*`) stays as it is.
    if let TypeKind::Borrow { mutable, inner, .. } = &ty.kind {
        if head_name(inner) == "CStr" {
            return "const char*".into();
        }
        let base = c_type_of(inner, table);
        if base.ends_with('*') {
            return base;
        }
        return if *mutable {
            format!("{base}*")
        } else {
            format!("const {base}*")
        };
    }
    let head = head_name(ty);
    if let Some(w) = c_alias_width(&head) {
        return match (head.as_str(), w) {
            ("c_int", _) => "int".into(),
            ("c_uint", _) => "unsigned int".into(),
            ("c_long", _) => "long".into(),
            (_, 64) => "size_t".into(),
            _ => "int".into(),
        };
    }
    match head.as_str() {
        "u8" => "uint8_t".into(),
        "u16" => "uint16_t".into(),
        "u32" => "uint32_t".into(),
        "u64" | "Fin" | "Nat" => "uint64_t".into(),
        "i8" => "int8_t".into(),
        "i16" => "int16_t".into(),
        "i32" => "int32_t".into(),
        "i64" => "int64_t".into(),
        "f32" => "float".into(),
        "f64" => "double".into(),
        "bool" => "bool".into(),
        "()" => "void".into(),
        "CStr" => "const char*".into(),
        other => {
            if let Some(f) = table.foreign.get(other) {
                f.c_type.clone()
            } else if table.structs.contains_key(other)
                || table
                    .struct_for_name(other.rsplit("::").next().unwrap_or(other), &[])
                    .is_some()
            {
                other.rsplit("::").next().unwrap_or(other).to_string()
            } else {
                // `&mut T`/`Option[&CStr]` etc. degrade to `void*` in the unit;
                // the authoritative check is the header prototype.
                "void*".into()
            }
        }
    }
}

/// Bound FFI metadata consumed by the LIR/LLVM stages.
#[derive(Clone, Debug, Default)]
pub struct BindTable {
    pub blocks: BTreeMap<String, BindBlock>,
}

impl BindTable {
    pub fn collect(
        items: &[lattice_ast::surface::Item],
        table: &TypeTable,
        out: &mut Vec<Diagnostic>,
    ) -> BindTable {
        let blocks = collect_blocks(items, table, out);
        let mut map = BTreeMap::new();
        for b in blocks {
            for f in &b.funs {
                map.insert(f.name.clone(), b.clone());
            }
        }
        BindTable { blocks: map }
    }

    pub fn caps(&self, name: &str) -> Vec<String> {
        self.blocks
            .get(name)
            .and_then(|b| b.cap.clone())
            .map(|c| vec![c])
            .unwrap_or_default()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_file;

    fn table() -> TypeTable {
        TypeTable::default()
    }

    fn block(src: &str) -> (BindBlock, Vec<Diagnostic>) {
        let file = parse_file(src);
        assert!(
            file.diagnostics.is_empty(),
            "{:?}",
            file.diagnostics
                .iter()
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
        );
        let mut diags = Vec::new();
        let t = table();
        let items = file.items;
        let blocks = collect_blocks(&items, &t, &mut diags);
        (blocks.into_iter().next().expect("one block"), diags)
    }

    const OPEN: &str = r#"
#[bind(lib = "sqlite3", header = "sqlite3.h", cap = "sql")]
extern "C" {
  #[blocking, replayable]
  fn sqlite3_open_v2(filename: &CStr, flags: c_int, vfs: Option[&CStr],
                     #[out] db: &mut Option[SqliteDb])
    -> (rc: c_int, out_db: Option[SqliteDb])
    eff(sql) cost(time <= 250000, work <= 250000, mem <= 4096);
}
"#;

    #[test]
    fn logical_lib_names_only() {
        assert!(validate_lib_name("sqlite3").is_ok());
        assert!(validate_lib_name("libsqlite3.so").is_err());
        assert!(validate_lib_name("/usr/lib/libsqlite3.so").is_err());
        assert!(validate_lib_name("../evil.dylib").is_err());
    }

    #[test]
    fn return_slots_are_canonical() {
        let (b, diags) = block(OPEN);
        assert!(diags.is_empty(), "{diags:?}");
        let f = &b.funs[0];
        let slots = f.slots(&table()).expect("slots");
        assert_eq!(slots[0].kind, FfiSlotKind::CReturn);
        assert_eq!(slots[1].kind, FfiSlotKind::Out);
        assert_eq!(slots[1].name, "db");
    }

    #[test]
    fn blocking_binds_need_axiom_cost() {
        let src = r#"
#[bind(lib = "c", header = "c.h")]
extern "C" {
  #[blocking]
  fn slow(x: c_int) -> (rc: c_int) eff() cost(time <= 1);
}
"#;
        let (_b, diags) = block(src);
        assert!(diags.iter().any(|d| d.subcode == Some("BLOCKING_COST")));
    }

    #[test]
    fn generated_unit_mentions_symbol_and_layout() {
        let (b, _) = block(OPEN);
        let unit = generate_unit(&b, &table());
        assert!(unit.contains("_lat_chk_sqlite3_open_v2"));
        assert!(unit.contains("&sqlite3_open_v2"));
        assert!(unit.contains("#include \"sqlite3.h\""));
    }

    #[test]
    fn preflight_reports_availability_honestly() {
        let (b, _) = block(OPEN);
        match preflight(&b, &table(), &[]) {
            Preflight::Unavailable { reason } => assert!(!reason.is_empty()),
            Preflight::Passed { .. } => {}
            Preflight::NoHeader { header } => assert_eq!(header, "sqlite3.h"),
            Preflight::Failed { output } => {
                // A real clang without sqlite3 headers legitimately fails here.
                assert!(output.contains("error") || output.contains("fatal"));
            }
        }
    }

    #[test]
    fn boundary_certs_reject_non_cabi_slots() {
        let src = r#"
#[bind(lib = "c", header = "c.h")]
extern "C" {
  fn weird(x: Secret[u64]) -> (rc: c_int) eff() cost(time <= 4, work <= 4, mem = 0);
}
"#;
        let (b, _) = block(src);
        let mut diags = Vec::new();
        let validated = HeaderCheck::Validated {
            unit_hash: "h".into(),
        };
        let certs = b.certificates(&table(), &validated, &mut diags);
        // No boundary certificate can be issued for a non-CAbi parameter.
        assert!(certs.is_empty());
        assert!(
            diags.iter().any(|d| d.subcode == Some("NOT_CABI")),
            "{diags:?}"
        );
    }
}
