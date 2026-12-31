//! §8 `E7014 TYPE_FORM`: the normal form of a type (`docs/design/TYPES.md` §3 B).
//!
//! In a parameter, result or field position a type is either **atomic** (a form
//! the language gives a literal notation for: a scalar, `&T`, `[T]`,
//! `Arr[T, n]`, `Vec[T]`, `String`, a capability handle, a type parameter) or a
//! **name** (a bare path: a `type`/`opaque type` of the module, a path into
//! another module, `Self`). Anything else is a *composite* spelling, and the two
//! rejections are the two ways a composite spelling stops carrying its weight:
//!
//! - `/TYPE_BLOAT` — its canonical text is over `[quality] type_budget` tokens
//!   (24 by default), so the reader is parsing instead of reading;
//! - `/TYPE_REPEAT` — the same composite spelling is written more than once in
//!   one module, so one fact lives in more than one place (§10.1).
//!
//! One implementation, two callers: `gates.rs` rejects with `E7014`, and
//! `lat format --types` reports the same findings and rewrites the ones it can
//! prove (`lattice-tool/src/rewrite.rs`). The spelling, the token count, the
//! verdict and the proposed declaration all come from here, so the report and
//! the rejection cannot drift apart.
//!
//! What the gate may not do is reject a form it cannot replace: §8 requires the
//! message to carry the `type` declaration that removes the finding, and a form
//! mentioning `Self` has none — a module-level `type` has no binding for `Self`.
//! Those findings are returned with `blocked` set, and `gates::check_type_form`
//! drops them while `lat fmt --types` still reports them (`docs/design/TYPES.md` §3 B,
//! "MUST NOT be raised").

use crate::types::type_key;
use lattice_ast::surface::{
    GenericParam, Generics, ImplItem, Item, ItemKind, TraitItem, Type, TypeArg, TypeKind,
};
use lattice_ast::Span;
use std::collections::BTreeSet;

/// The default `[quality] type_budget` (`docs/design/TYPES.md` §3 B), in tokens.
///
/// Declared once, in `lattice_ast::manifest` — the layer that also parses the
/// field — and re-exported here for the callers that only speak about types.
pub use lattice_ast::manifest::TYPE_BUDGET;

/// Which of the two rejections a finding is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Over the token budget.
    Bloat,
    /// Written more than once in one module.
    Repeat,
}

impl Kind {
    /// The §15.1 subcode.
    pub fn subcode(self) -> &'static str {
        match self {
            Kind::Bloat => "TYPE_BLOAT",
            Kind::Repeat => "TYPE_REPEAT",
        }
    }
}

/// One composite spelling, and why it is a finding.
#[derive(Clone, Debug)]
pub struct Finding {
    pub kind: Kind,
    /// The canonical spelling — `types::type_key`, which is also what the alias
    /// declaration must say and what the formatter inserts.
    pub text: String,
    /// Tokens in that spelling.
    pub tokens: usize,
    /// How many times the spelling occurs in the module.
    pub repeats: usize,
    /// One span per occurrence, in source order (the AST's span: it may run past
    /// the type, so a rewriting caller refines it against the token stream).
    pub spans: Vec<Span>,
    /// Type parameters of the enclosing items that the spelling mentions, in the
    /// order they appear. The declaration takes them as its own parameters.
    pub params: Vec<String>,
    /// Why no `type` declaration of this language could express the finding.
    pub blocked: Option<&'static str>,
    /// The name the declaration would take.
    pub name: Option<String>,
    /// The declaration that removes the finding, when one exists.
    pub patch: Option<String>,
}

/// Is the type one of the forms the language writes without a name?
///
/// The list is §8's: `()`, the scalars, `Fin`/`Nat`, the capability handles,
/// `&T`, `[T]`, `Arr[T, n]`, `Vec[T]`, `String`, `Self`, a type parameter of the
/// enclosing item, and **a name of the module applied to types**. `names` is the
/// union of the item's type parameters and the types the module declares
/// (`type`, `opaque`, `struct`, `enum`, and what it imports): a name is read as
/// one word, so what it is applied to is the arguments' business, not the
/// reader's — while `Option[u64]`, a prelude type nobody declared, is a
/// spelling the module is expected to name for itself.
pub fn atomic(ty: &Type, names: &BTreeSet<String>) -> bool {
    match &ty.kind {
        TypeKind::Unit => true,
        // §8 lists `&T` and `[T]` as atoms for *every* `T`: the reader stops at
        // the `&`, so what follows cannot be a wall.
        TypeKind::Borrow { .. } => true,
        TypeKind::Slice(_) => true,
        // A mode is not what makes a wall: `own Holder` is read as one word and
        // `own Arr[u64, 2]` is read as an atom that is also an atom bare.
        TypeKind::Own(inner) => atomic(inner, names),
        TypeKind::Path { path, args } => {
            let Some(head) = path.segments.last() else {
                return false;
            };
            match head.name.as_str() {
                "Arr" | "Vec" | "String" | "str" | "Cap" | "Ptr" | "Region" | "LockLevel"
                | "CellTicket" | "Escrow" | "Mmio" | "Fin" | "Nat" | "bool" | "char" | "u8"
                | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64" | "f16" | "bf16" | "f32"
                | "f64" | "Self" => true,
                // A bare path is a name (`docs/design/TYPES.md` §3 B item 2): it is read
                // as one word whatever it points at. An applied one is a name
                // only when the module does declare it.
                name => names.contains(name) || args.is_empty(),
            }
        }
        _ => false,
    }
}

/// The types a module gives a name to: an alias, an opaque type, a nominal type,
/// and whatever it imports (`docs/design/TYPES.md` §3 B item 2).
fn declared_names(items: &[Item]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for item in items {
        match &item.kind {
            ItemKind::TypeAlias(a) => {
                out.insert(a.name.name.clone());
            }
            ItemKind::Opaque(o) => {
                out.insert(o.name.name.clone());
            }
            ItemKind::Struct(st) => {
                out.insert(st.name.name.clone());
            }
            ItemKind::Enum(e) => {
                out.insert(e.name.name.clone());
            }
            ItemKind::Mod(m) => {
                if let Some(items) = &m.items {
                    out.extend(declared_names(items));
                }
            }
            ItemKind::Use(u) => {
                if let Some(alias) = &u.alias {
                    out.insert(alias.name.clone());
                }
                for name in &u.group {
                    out.insert(name.name.clone());
                }
                if let Some(path) = &u.path {
                    if let Some(last) = path.segments.last() {
                        out.insert(last.name.clone());
                    }
                }
            }
            _ => {}
        }
    }
    out
}

/// Whether the type mentions `Self` anywhere.
fn mentions_self(ty: &Type) -> bool {
    let mut found = false;
    for_each_path(ty, &mut |path| {
        if path.segments.first().is_some_and(|s| s.name == "Self") {
            found = true;
        }
    });
    found
}

/// The generic parameters of the item that the type mentions, in the order they
/// occur in the canonical spelling (so the declaration is deterministic).
fn mentioned_params(text: &str, generics: &BTreeSet<String>) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for word in text.split(|c: char| !(c.is_alphanumeric() || c == '_')) {
        if generics.contains(word) && !out.iter().any(|p| p == word) {
            out.push(word.to_string());
        }
    }
    out
}

fn for_each_path(ty: &Type, f: &mut impl FnMut(&lattice_ast::surface::Path)) {
    match &ty.kind {
        TypeKind::Own(inner) => for_each_path(inner, f),
        TypeKind::Borrow { inner, .. } => for_each_path(inner, f),
        TypeKind::Slice(inner) => for_each_path(inner, f),
        TypeKind::Tuple(items) => items.iter().for_each(|t| for_each_path(t, f)),
        TypeKind::Path { path, args } => {
            f(path);
            for arg in args {
                if let TypeArg::Type(t) = arg {
                    for_each_path(t, f);
                }
            }
        }
        TypeKind::Some(bound) | TypeKind::Any(bound) => {
            for arg in &bound.args {
                if let TypeArg::Type(t) = arg {
                    for_each_path(t, f);
                }
            }
            if let Some((args, ret)) = &bound.fn_sugar {
                for t in args {
                    for_each_path(t, f);
                }
                if let Some(t) = ret {
                    for_each_path(t, f);
                }
            }
        }
        TypeKind::Unit | TypeKind::Never => {}
    }
}

/// Tokens in a canonical spelling. The count is lexical — the same tokens the
/// reader's eye stops on — and the spelling is canonical, so two runs of the same
/// program cannot disagree about it.
pub fn token_count(text: &str) -> usize {
    let (tokens, _) = lattice_parser::lex(text);
    // The lexer always ends with `Eof` (`lexer.rs`); it is not a token of the
    // type, and counting it would let the budget drift by one for every type.
    tokens.len().saturating_sub(1)
}

/// The names a `type` declaration may not take: everything that resolves in the
/// module, including an import's alias (`docs/design/TYPES.md` §3 C).
fn taken_names(items: &[Item]) -> Vec<String> {
    items
        .iter()
        .filter_map(|i| match &i.kind {
            ItemKind::Fn(f) => Some(f.name.name.clone()),
            ItemKind::Struct(s) => Some(s.name.name.clone()),
            ItemKind::Enum(e) => Some(e.name.name.clone()),
            ItemKind::Trait(t) => Some(t.name.name.clone()),
            ItemKind::TypeAlias(a) => Some(a.name.name.clone()),
            ItemKind::Opaque(o) => Some(o.name.name.clone()),
            ItemKind::Mod(m) => Some(m.name.name.clone()),
            ItemKind::Const(c) => Some(c.name.name.clone()),
            ItemKind::Use(u) => u
                .alias
                .clone()
                .or_else(|| u.group.last().cloned())
                .or_else(|| u.path.as_ref().and_then(|p| p.segments.last().cloned()))
                .map(|i| i.name),
            _ => None,
        })
        .collect()
}

/// A mechanical name for a spelling: the constructor plus the heads of its
/// arguments (`Option[u64]` → `OptionU64`, `Result[(), FmtErr]` → `ResultFmtErr`),
/// a structural word where there is no constructor to borrow (`own Arr[u64, 2]`
/// → `OwnArrU64`, `(T, u64)` → `TupleTU64`), and a counter when the name is
/// taken. Mechanical on purpose: the message proposes the name, and a name a
/// reader has to invent is a decision, not a patch.
pub fn name_for(text: &str, taken: &[String], generics: &[String]) -> String {
    let mut parts: Vec<String> = Vec::new();
    collect_name(text, &mut parts);
    // A name is a type word, not a parameter: `(T, u64)` names the *shape*, and
    // the parameter comes back as a parameter of the declaration.
    parts.retain(|p| !p.is_empty() && !generics.contains(p));
    if parts.is_empty() {
        parts.push("Abbrev".to_string());
    }
    let base: String = parts.concat();
    // `docs/design/TYPES.md` §3 C: the constructor plus a counter when the mechanical
    // name is too long to read — never a truncation, which would cut a name in
    // the middle of a type it is supposed to stand for.
    let mut base = base;
    let mut force_counter = false;
    if base.len() > 32 {
        base = parts[0].clone();
        force_counter = true;
    }
    if !force_counter && !taken.contains(&base) && !generics.contains(&base) {
        return base;
    }
    for n in 2.. {
        let candidate = format!("{base}{n}");
        if !taken.contains(&candidate) && !generics.contains(&candidate) {
            return candidate;
        }
    }
    unreachable!("an unbounded counter terminates")
}

/// Push the words a spelling is made of, outside in.
fn collect_name(text: &str, parts: &mut Vec<String>) {
    let t = text.trim();
    if let Some(rest) = t.strip_prefix("own ") {
        parts.push("Own".to_string());
        return collect_name(rest, parts);
    }
    if let Some(rest) = t.strip_prefix("&mut ").or_else(|| t.strip_prefix('&')) {
        parts.push("Ref".to_string());
        return collect_name(rest, parts);
    }
    if let Some(inner) = t.strip_prefix('[').and_then(|r| r.strip_suffix(']')) {
        parts.push("Slice".to_string());
        return collect_name(inner, parts);
    }
    if let Some(inner) = t.strip_prefix('(').and_then(|r| r.strip_suffix(')')) {
        parts.push("Tuple".to_string());
        for arg in split_top_level(inner) {
            collect_name(&arg, parts);
        }
        return;
    }
    let (head, args) = match t.find('[') {
        Some(at) if t.ends_with(']') => (&t[..at], Some(&t[at + 1..t.len() - 1])),
        _ => (t, None),
    };
    let word = head.rsplit("::").next().unwrap_or(head).trim();
    if !word.is_empty() {
        parts.push(pascalise(word));
    }
    let Some(args) = args else {
        return;
    };
    for arg in split_top_level(args) {
        let a = arg.trim();
        if a.is_empty() || a == "()" {
            continue;
        }
        let structural = a.starts_with("own ")
            || a.starts_with('&')
            || a.starts_with('(')
            || a.starts_with('[')
            // An applied type is structure too: `Result[Vec[u8]]` is not a word.
            || a.contains('[');
        if structural {
            collect_name(a, parts);
        } else if a.chars().all(|c| c.is_ascii_digit()) {
            // A const argument is part of the type's identity, so it stays in the
            // name — `Arr[u8, 3]` and `Arr[u8, 4]` are different types and may not
            // become one name that a counter then numbers.
            parts.push(format!("N{a}"));
        } else {
            let w = a.rsplit("::").next().unwrap_or(a);
            parts.push(pascalise(w));
        }
    }
}

/// `u64` → `U64`, `FmtErr` → `FmtErr`, `str` → `Str`.
fn pascalise(word: &str) -> String {
    let mut chars = word.chars();
    match chars.next() {
        Some(first) => format!("{}{}", first.to_uppercase(), chars.as_str()),
        None => String::new(),
    }
}

/// Split on commas at bracket depth zero.
fn split_top_level(inner: &str) -> Vec<String> {
    let mut depth = 0i32;
    let mut arg = String::new();
    let mut args: Vec<String> = Vec::new();
    for c in inner.chars() {
        match c {
            '[' | '(' => depth += 1,
            ']' | ')' => depth -= 1,
            ',' if depth == 0 => {
                args.push(std::mem::take(&mut arg));
                continue;
            }
            _ => {}
        }
        arg.push(c);
    }
    args.push(arg);
    args
}

/// Every `E7014` finding of one module's items, in source order.
///
/// `items` is the surface as the programmer wrote it: aliases are expanded after
/// this point, so a name is still a name here.
pub fn findings(items: &[Item], budget: usize) -> Vec<Finding> {
    let taken = taken_names(items);
    let declared = declared_names(items);
    let mut out = Vec::new();
    collect(items, budget, &taken, &declared, &mut out);
    out
}

fn collect(
    items: &[Item],
    budget: usize,
    taken: &[String],
    declared: &BTreeSet<String>,
    out: &mut Vec<Finding>,
) {
    let mut seen: Vec<Seen> = Vec::new();
    for item in items {
        match &item.kind {
            ItemKind::Mod(m) => {
                if let Some(items) = &m.items {
                    collect(items, budget, taken, &declared_names(items), out);
                }
            }
            ItemKind::Fn(f) => visit_fn(&f.params, &f.ret, &f.generics, declared, &mut seen),
            ItemKind::Struct(s) => {
                let generics = names(&s.generics);
                for field in &s.fields {
                    visit(&field.ty, &generics, declared, &mut seen);
                }
            }
            ItemKind::Enum(e) => {
                let generics = names(&e.generics);
                for variant in &e.variants {
                    for ty in &variant.payload {
                        visit(ty, &generics, declared, &mut seen);
                    }
                }
            }
            ItemKind::Trait(t) => {
                for it in &t.items {
                    if let TraitItem::Fn(f) = it {
                        visit_fn(&f.params, &f.ret, &f.generics, declared, &mut seen);
                    }
                }
            }
            ItemKind::Impl(i) => {
                for it in &i.items {
                    if let ImplItem::Fn(f) = it {
                        visit_fn(&f.params, &f.ret, &f.generics, declared, &mut seen);
                    }
                }
            }
            _ => {}
        }
    }
    let mut findings = Vec::new();
    for seen in seen {
        let kind = if seen.tokens > budget {
            Kind::Bloat
        } else if seen.spans.len() > 1 {
            Kind::Repeat
        } else {
            continue;
        };
        let blocked = if seen.blocked {
            Some("mentions `Self`, which a module-level `type` has no binding for")
        } else {
            None
        };
        let mut name = None;
        let mut patch = None;
        if blocked.is_none() {
            let n = name_for(&seen.text, taken, &seen.params);
            let params = if seen.params.is_empty() {
                String::new()
            } else {
                format!("[{}]", seen.params.join(", "))
            };
            patch = Some(format!("pub type {n}{params} = {};", seen.text));
            name = Some(n);
        }
        findings.push(Finding {
            kind,
            text: seen.text,
            tokens: seen.tokens,
            repeats: seen.spans.len(),
            spans: seen.spans,
            params: seen.params,
            blocked,
            name,
            patch,
        });
    }
    out.extend(findings);
}

/// One spelling accumulated over one module.
struct Seen {
    text: String,
    tokens: usize,
    spans: Vec<Span>,
    params: Vec<String>,
    blocked: bool,
}

fn names(g: &Generics) -> BTreeSet<String> {
    g.params
        .iter()
        .map(|p| match p {
            GenericParam::Type(id, _) | GenericParam::Const(id, _) => id.name.clone(),
            GenericParam::Lifetime(l, _) => format!("'{l}"),
        })
        .collect()
}

fn visit_fn(
    params: &[lattice_ast::surface::Param],
    ret: &Option<lattice_ast::surface::RetTy>,
    generics: &Generics,
    declared: &BTreeSet<String>,
    seen: &mut Vec<Seen>,
) {
    let g = names(generics);
    for p in params {
        if let Some(ty) = p.ty() {
            visit(ty, &g, declared, seen);
        }
    }
    if let Some(r) = ret {
        for c in &r.components {
            visit(&c.ty, &g, declared, seen);
        }
    }
}

/// Whether the spelling is nothing but the item's own parameters under one head
/// (`Result[T, E]`).
///
/// The declaration for it would be `pub type X[T, E] = Result[T, E];` — a
/// renaming of parameters that hides no fact, so the parameter list of the
/// declaration costs more than the spelling it replaces. `Result[T, E]` written
/// twice is a signature being polymorphic, not one fact living in two places.
fn is_renaming(text: &str, generics: &BTreeSet<String>) -> bool {
    let Some(at) = text.find('[') else {
        return false;
    };
    if !text.ends_with(']') {
        return false;
    }
    let args = split_top_level(&text[at + 1..text.len() - 1]);
    !args.is_empty() && args.iter().all(|a| generics.contains(a.trim()))
}

fn visit(
    ty: &Type,
    generics: &BTreeSet<String>,
    declared: &BTreeSet<String>,
    seen: &mut Vec<Seen>,
) {
    let union: BTreeSet<String> = generics.union(declared).cloned().collect();
    if atomic(ty, &union) {
        return;
    }
    let text = type_key(ty);
    if is_renaming(&text, generics) {
        return;
    }
    let tokens = token_count(&text);
    let params = mentioned_params(&text, generics);
    let blocked = mentions_self(ty);
    if let Some(entry) = seen
        .iter_mut()
        .find(|e| e.text == text && e.params == params)
    {
        entry.spans.push(ty.span);
        return;
    }
    seen.push(Seen {
        text,
        tokens,
        spans: vec![ty.span],
        params,
        blocked,
    });
}
