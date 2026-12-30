//! Surface LATTICE AST, following the normative grammar of SPEC §3.1.

use crate::span::Span;
use crate::tok::{Punct, Token};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

impl Ident {
    pub fn new(name: impl Into<String>, span: Span) -> Ident {
        Ident {
            name: name.into(),
            span,
        }
    }
    pub fn as_str(&self) -> &str {
        &self.name
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Path {
    pub segments: Vec<Ident>,
    pub span: Span,
}

impl Path {
    pub fn new(segments: Vec<Ident>, span: Span) -> Path {
        Path { segments, span }
    }
    pub fn single(id: Ident) -> Path {
        let span = id.span;
        Path {
            segments: vec![id],
            span,
        }
    }
    pub fn text(&self) -> String {
        self.segments
            .iter()
            .map(|s| s.name.as_str())
            .collect::<Vec<_>>()
            .join("::")
    }
    pub fn last(&self) -> Option<&Ident> {
        self.segments.last()
    }
}

// ---------------------------------------------------------------------------
// Attributes and visibility
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
pub enum AttrValue {
    Str(String),
    Int(i128),
    Float(f64),
    Ident(String),
}

#[derive(Clone, Debug, PartialEq)]
pub enum AttrArg {
    Flag(Ident),
    NameValue(Ident, AttrValue),
    Lit(AttrValue),
}

#[derive(Clone, Debug, PartialEq)]
pub enum CfgExpr {
    Atom { fact: Ident, value: Option<String> },
    Not(Box<CfgExpr>),
    And(Box<CfgExpr>, Box<CfgExpr>),
    Or(Box<CfgExpr>, Box<CfgExpr>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Attr {
    /// `#[cfg(expr)]`
    Cfg(CfgExpr),
    /// `#[name]` or `#[name(args)]`
    Plain {
        name: Ident,
        args: Vec<AttrArg>,
        span: Span,
    },
}

impl Attr {
    pub fn name(&self) -> &str {
        match self {
            Attr::Cfg(_) => "cfg",
            Attr::Plain { name, .. } => name.as_str(),
        }
    }
    pub fn span(&self) -> Span {
        match self {
            Attr::Cfg(_) => Span::dummy(),
            Attr::Plain { span, .. } => *span,
        }
    }
    pub fn string_arg(&self, key: &str) -> Option<&str> {
        match self {
            Attr::Plain { args, .. } => args.iter().find_map(|a| match a {
                AttrArg::NameValue(id, AttrValue::Str(s)) if id.name == key => Some(s.as_str()),
                _ => None,
            }),
            Attr::Cfg(_) => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Vis {
    Private,
    Pub,
    PubCrate,
    PubMod,
}

impl Vis {
    pub fn is_public(self) -> bool {
        !matches!(self, Vis::Private)
    }
}

// ---------------------------------------------------------------------------
// Types
// ---------------------------------------------------------------------------

// The variants hold whole expressions and types; boxing them would change every
// constructor and pattern in the workspace for a few hundred bytes per argument.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, Debug, PartialEq)]
pub enum TypeArg {
    Type(Type),
    Const(Expr),
    Lifetime(String),
    Range(Expr, Option<Expr>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Bound {
    pub path: Path,
    pub args: Vec<TypeArg>,
    /// `Fn(A) -> B` sugar.
    pub fn_sugar: Option<(Vec<Type>, Option<Box<Type>>)>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TypeKind {
    /// `own T`
    Own(Box<Type>),
    /// `&T`, `&'a T`, `&mut T`
    Borrow {
        lifetime: Option<String>,
        mutable: bool,
        inner: Box<Type>,
    },
    Path {
        path: Path,
        args: Vec<TypeArg>,
    },
    /// `[T]`
    Slice(Box<Type>),
    Tuple(Vec<Type>),
    Unit,
    Never,
    /// `some T` (`docs/design/TYPES.md` §A, D-118): a hidden type
    /// parameter bounded by `T` — syntax over monomorphisation, with no
    /// runtime representation of its own. Desugared before the type
    /// table in argument position (`someany::desugar`); in result
    /// position the hidden parameter is solved from the body.
    Some(Bound),
    /// `any T` (`docs/design/TYPES.md` §A, D-118): the *closed*
    /// existential over every implementation of the trait `T` in the
    /// program — a tag plus the largest variant. The set is closed by
    /// construction and checked (`OPEN_SET`); there is no `dyn`.
    Any(Bound),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Type {
    pub kind: TypeKind,
    pub span: Span,
}

impl Type {
    pub fn new(kind: TypeKind, span: Span) -> Type {
        Type { kind, span }
    }
    pub fn unit(span: Span) -> Type {
        Type::new(TypeKind::Unit, span)
    }
    pub fn path(path: Path) -> Type {
        let span = path.span;
        Type::new(TypeKind::Path { path, args: vec![] }, span)
    }
    /// Strip `own`/`&`/`&mut` wrappers.
    pub fn strip_mode(&self) -> &Type {
        match &self.kind {
            TypeKind::Own(inner) => inner.strip_mode(),
            TypeKind::Borrow { inner, .. } => inner.strip_mode(),
            _ => self,
        }
    }
    pub fn mode(&self) -> Mode {
        match &self.kind {
            TypeKind::Own(_) => Mode::Own,
            TypeKind::Borrow { mutable, .. } => {
                if *mutable {
                    Mode::BorrowMut
                } else {
                    Mode::Borrow
                }
            }
            _ => Mode::Elided,
        }
    }
    pub fn describe(&self) -> String {
        match &self.kind {
            TypeKind::Own(t) => format!("own {}", t.describe()),
            TypeKind::Borrow {
                lifetime,
                mutable,
                inner,
            } => {
                let lt = lifetime
                    .as_ref()
                    .map(|l| format!("'{l} "))
                    .unwrap_or_default();
                format!(
                    "&{}{}{}",
                    lt,
                    if *mutable { "mut " } else { "" },
                    inner.describe()
                )
            }
            TypeKind::Path { path, args } => {
                if args.is_empty() {
                    path.text()
                } else {
                    format!("{}[...]", path.text())
                }
            }
            TypeKind::Slice(t) => format!("[{}]", t.describe()),
            TypeKind::Tuple(ts) => format!(
                "({})",
                ts.iter()
                    .map(|t| t.describe())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            TypeKind::Unit => "()".into(),
            TypeKind::Never => "!".into(),
            TypeKind::Some(b) => format!("some {}", b.path.text()),
            TypeKind::Any(b) => format!("any {}", b.path.text()),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    /// implicit (copy for `Copy` types, linear otherwise) — §4.2
    Elided,
    Own,
    Borrow,
    BorrowMut,
}

// ---------------------------------------------------------------------------
// Generic parameters
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
pub enum GenericParam {
    Lifetime(String, Span),
    Const(Ident, Type),
    Type(Ident, Vec<Bound>),
}

impl GenericParam {
    pub fn name(&self) -> String {
        match self {
            GenericParam::Lifetime(l, _) => format!("'{l}"),
            GenericParam::Const(id, _) => id.name.clone(),
            GenericParam::Type(id, _) => id.name.clone(),
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Generics {
    pub params: Vec<GenericParam>,
    pub span: Span,
}

// ---------------------------------------------------------------------------
// Parameters, clauses, signatures
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
pub enum ParamKind {
    SelfValue,
    SelfRef {
        mutable: bool,
    },
    Named {
        name: Ident,
        node: Option<Ident>,
        ty: Type,
    },
    /// Attribute-only slot (bind sentinel, §7.2).
    AttrOnly(Vec<Attr>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Param {
    pub attrs: Vec<Attr>,
    pub kind: ParamKind,
    pub span: Span,
}

impl Param {
    pub fn named(&self) -> Option<&Ident> {
        match &self.kind {
            ParamKind::Named { name, .. } => Some(name),
            _ => None,
        }
    }
    pub fn ty(&self) -> Option<&Type> {
        match &self.kind {
            ParamKind::Named { ty, .. } => Some(ty),
            ParamKind::SelfRef { .. } => None,
            _ => None,
        }
    }
    pub fn has_attr(&self, name: &str) -> bool {
        self.attrs.iter().any(|a| a.name() == name)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CostDim {
    Time,
    Work,
    Mem,
    /// The critical-path dimension (§4.7 grammar: "the opt-in model").
    /// Unlike `time`/`work`/`mem` it resolves only where written —
    /// synthesis owes it only to a function that asked (`<= auto`) or
    /// declared it; omission is no claim, not ⊤ (COST-AUTO Phase C).
    Span,
    Model,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CostOp {
    Le,
    Eq,
}

#[derive(Clone, Debug, PartialEq)]
pub struct CostBound {
    pub dim: CostDim,
    pub op: CostOp,
    pub expr: Expr,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct EffectSet {
    pub caps: Vec<Ident>,
    pub span: Span,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Clauses {
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub eff: Option<EffectSet>,
    pub cost: Vec<CostBound>,
    pub meas: Option<(Box<Expr>, String)>,
    /// `provides(k = path, …)` — a root names what serves a capability kind
    /// (§4.4, `docs/design/TESTABILITY.md` §2a). Only a root may write it, and only
    /// for a kind it declares in its own `eff`.
    pub provides: Vec<Provide>,
    pub span: Span,
}

/// One `provides` entry: the capability kind and the provider that serves it.
///
/// The provider is a *type* — the one implementing the kind's provider trait
/// (`#[provider(k)]`) — so the clause names a static fact, not a value: the
/// value is still passed explicitly, because §3.3 has no implicit threading.
#[derive(Clone, Debug, PartialEq)]
pub struct Provide {
    pub kind: Ident,
    /// The provider construction (Block 8): an expression evaluated in the
    /// root's scope at entry, its value bound under the kind's name for the
    /// body. Was a bare type path until Block 8 — a clause that named the
    /// type but constructed nothing.
    pub value: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct NamedType {
    pub name: Option<Ident>,
    pub ty: Type,
    pub node: Option<Ident>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct RetTy {
    pub components: Vec<NamedType>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Proof {
    pub steps: Vec<TacticStep>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TacticStep {
    pub name: Ident,
    pub args: Vec<Expr>,
}

// ---------------------------------------------------------------------------
// Blocks, statements, expressions
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
    pub span: Span,
}

impl Block {
    pub fn empty(span: Span) -> Block {
        Block {
            stmts: vec![],
            tail: None,
            span,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct StateInit {
    pub name: Ident,
    pub ty: Option<Type>,
    pub value: Expr,
}

/// One step of a place: `Place ::= IDENT ("." IDENT | "[" Expr "]")*` (§3.1).
#[derive(Clone, Debug, PartialEq)]
pub enum PlaceStep {
    /// `.name`
    Field(Ident),
    /// `[expr]`
    Index(Box<Expr>),
}

impl PlaceStep {
    pub fn span(&self) -> Span {
        match self {
            PlaceStep::Field(id) => id.span,
            PlaceStep::Index(e) => e.span,
        }
    }
}

/// An assignable place (§3.1 `Place`, §3.4 `p = e`/`p op= e`): a root binding
/// plus the projections that reach into it. The root keeps its `Ident` because
/// the root is what must be `mut` and what a store rebinds.
#[derive(Clone, Debug, PartialEq)]
pub struct Place {
    pub root: Ident,
    pub steps: Vec<PlaceStep>,
}

impl Place {
    /// `p.f` reads as an expression; a place is only a *store* target in
    /// statement position, so the read form is what the checker needs to type
    /// an `own` replacement and what `lat view` prints.
    pub fn as_expr(&self) -> Expr {
        let mut expr = Expr::new(
            ExprKind::Path {
                path: Path::new(vec![self.root.clone()], self.root.span),
                args: Vec::new(),
            },
            self.root.span,
        );
        for step in &self.steps {
            let span = expr.span.join(step.span());
            expr = Expr::new(
                match step {
                    PlaceStep::Field(name) => ExprKind::Field {
                        recv: Box::new(expr),
                        name: name.clone(),
                    },
                    PlaceStep::Index(index) => ExprKind::Index {
                        recv: Box::new(expr),
                        index: index.clone(),
                        range_end: None,
                        ty_arg: None,
                    },
                },
                span,
            );
        }
        expr
    }
}

/// `AssignOp ::= "=" | "+=" | "-=" | "*=" | "/=" | "%="` (§3.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssignOp {
    Assign,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
}

impl AssignOp {
    /// The arithmetic operator a compound assignment stands for (§3.4:
    /// `p op= e` is sugar for `p = p op e`).
    pub fn binary(self) -> Option<BinOp> {
        match self {
            AssignOp::Assign => None,
            AssignOp::Add => Some(BinOp::Add),
            AssignOp::Sub => Some(BinOp::Sub),
            AssignOp::Mul => Some(BinOp::Mul),
            AssignOp::Div => Some(BinOp::Div),
            AssignOp::Rem => Some(BinOp::Rem),
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            AssignOp::Assign => "=",
            AssignOp::Add => "+=",
            AssignOp::Sub => "-=",
            AssignOp::Mul => "*=",
            AssignOp::Div => "/=",
            AssignOp::Rem => "%=",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct NamedAssign {
    pub name: Ident,
    pub value: Expr,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Stmt {
    Let {
        pattern: Pattern,
        ty: Option<Type>,
        value: Expr,
        by: Option<Proof>,
        /// `let mut x = …`. The writability of a place's root is `E2007` (§3.4),
        /// so the declaration has to keep the flag: `Pattern::Bind` does not.
        mutable: bool,
        span: Span,
    },
    Assign {
        name: Ident,
        value: Expr,
        span: Span,
    },
    /// `Place AssignOp Expr ";"` (§3.1). A store through a field or an index
    /// keeps the place, because the place — not the value — is what the store
    /// has to rebuild (§3.4).
    AssignPlace {
        place: Place,
        op: AssignOp,
        value: Expr,
        span: Span,
    },
    Assert {
        cond: Expr,
        by: Option<Proof>,
        span: Span,
    },
    Return {
        values: Vec<Expr>,
        by: Option<Proof>,
        span: Span,
    },
    Break {
        values: Vec<Expr>,
        span: Span,
    },
    Continue {
        span: Span,
    },
    Next {
        assigns: Vec<NamedAssign>,
        span: Span,
    },
    Done {
        value: Expr,
        span: Span,
    },
    Yield {
        value: Expr,
        span: Span,
    },
    Stop {
        value: Expr,
        span: Span,
    },
    SendTag {
        tag: Ident,
        src: Ident,
        dst: Ident,
        span: Span,
    },
    Expr(Expr),
    /// A *block-like* expression in statement position **without** a `;`
    /// (§3.1 decision point (a)). The parser cannot reject it — a block-like
    /// expression is a legal statement — but its type must be `()` or `!`,
    /// which only the checker can see. `Stmt::Expr` keeps the `;` case, where
    /// any value type may be discarded.
    Value(Expr),
}

impl Stmt {
    pub fn span(&self) -> Span {
        match self {
            Stmt::Let { span, .. }
            | Stmt::Assign { span, .. }
            | Stmt::AssignPlace { span, .. }
            | Stmt::Assert { span, .. }
            | Stmt::Return { span, .. }
            | Stmt::Break { span, .. }
            | Stmt::Continue { span }
            | Stmt::Next { span, .. }
            | Stmt::Done { span, .. }
            | Stmt::Yield { span, .. }
            | Stmt::Stop { span, .. }
            | Stmt::SendTag { span, .. } => *span,
            Stmt::Expr(e) | Stmt::Value(e) => e.span,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Lit {
    Int {
        value: i128,
        suffix: Option<String>,
    },
    Float {
        value: f64,
        suffix: Option<String>,
    },
    Str(String),
    ByteStr(Vec<u8>),
    Char(char),
    Bool(bool),
    /// `#<hex>`
    Hash(String),
    /// `#ident`
    HashIdent(String),
}

#[derive(Clone, Debug, PartialEq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    In,
}

#[derive(Clone, Debug, PartialEq)]
pub enum UnOp {
    Neg,
    Not,
    Deref, // `&e` — reborrow
    MutRef,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Arm {
    pub pattern: Pattern,
    pub guard: Option<Expr>,
    pub body: Block,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FieldInit {
    pub name: Ident,
    pub value: Expr,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ClosureParam {
    pub pattern: Pattern,
    pub ty: Option<Type>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Lane {
    pub name: Ident,
    pub value: Expr,
    pub by: Option<Proof>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Builtin {
    Alloc {
        args: Vec<Expr>,
    },
    TryAlloc {
        args: Vec<Expr>,
    },
    Send {
        value: Box<Expr>,
        src: Ident,
        dst: Ident,
        within: Option<Box<Expr>>,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

impl Expr {
    pub fn new(kind: ExprKind, span: Span) -> Expr {
        Expr { kind, span }
    }
    pub fn unit(span: Span) -> Expr {
        Expr::new(ExprKind::Tuple(vec![]), span)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    /// `[a, b, c]` — a fixed array literal (§3.2 `Arr[T, n]`). The length is
    /// part of the type, so the element count is the array's length; the
    /// elements must all have one type, which is how `T` is fixed.
    Array {
        elems: Vec<Expr>,
    },
    Lit(Lit),
    Path {
        path: Path,
        args: Vec<TypeArg>,
    },
    Block(Block),
    UnsafeBlock(Block),
    If {
        cond: Box<Expr>,
        then_block: Block,
        else_block: Option<Box<Expr>>,
    },
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<Arm>,
    },
    For {
        var: Ident,
        lo: Box<Expr>,
        hi: Box<Expr>,
        state: Vec<StateInit>,
        inv: Option<Box<Expr>>,
        body: Block,
    },
    While {
        cond: Box<Expr>,
        state: Vec<StateInit>,
        meas: Option<(Box<Expr>, String)>,
        inv: Option<Box<Expr>>,
        init_by: Option<Proof>,
        body: Block,
        else_block: Option<Block>,
    },
    Fold {
        state: Vec<StateInit>,
        meas: Option<(Box<Expr>, String)>,
        inv: Option<Box<Expr>>,
        init_by: Option<Proof>,
        body: Block,
    },
    Par {
        with: Option<Ident>,
        lanes: Vec<Lane>,
    },
    Closure {
        is_move: bool,
        params: Vec<ClosureParam>,
        ret: Option<Type>,
        body: Box<Expr>,
    },
    StructLit {
        path: Path,
        args: Vec<TypeArg>,
        fields: Vec<FieldInit>,
        base: Option<Box<Expr>>,
    },
    Tuple(Vec<Expr>),
    Unary {
        op: UnOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Cast {
        expr: Box<Expr>,
        ty: Type,
    },
    TryElse {
        expr: Box<Expr>,
        pattern: Option<Pattern>,
        handler: Block,
    },
    Propagate(Box<Expr>),
    Await(Box<Expr>),
    Call {
        callee: Box<Expr>,
        args: Vec<Expr>,
    },
    MethodCall {
        recv: Box<Expr>,
        name: Ident,
        args: Vec<TypeArg>,
        call_args: Vec<Expr>,
    },
    Field {
        recv: Box<Expr>,
        name: Ident,
    },
    TupleIndex {
        recv: Box<Expr>,
        index: u32,
    },
    Index {
        recv: Box<Expr>,
        index: Box<Expr>,
        range_end: Option<Option<Box<Expr>>>,
        ty_arg: Option<Type>,
    },
    SurfaceCall {
        name: Ident,
        delim: Punct,
        tokens: Vec<TokenTree>,
    },
    Builtin(Builtin),
    /// `forall(…) => …` / `exists(…) => …` (contracts only)
    Quantified {
        forall: bool,
        params: Vec<Param>,
        body: Box<Expr>,
    },
    /// `a -> b` / `a <-> b` in contracts
    Implies {
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        iff: bool,
    },
}

/// A captured token tree (§3.4).
#[derive(Clone, Debug, PartialEq)]
pub enum TokenTree {
    Delimited {
        delim: Punct,
        inner: Vec<TokenTree>,
        span: Span,
    },
    Leaf(Token),
}

impl TokenTree {
    pub fn span(&self) -> Span {
        match self {
            TokenTree::Delimited { span, .. } => *span,
            TokenTree::Leaf(t) => t.span,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Pattern {
    Wild(Span),
    Lit(Lit, Span),
    Range {
        lo: Box<Pattern>,
        hi: Box<Pattern>,
        span: Span,
    },
    Ref(Ident),
    Own(Ident),
    Bind(Ident),
    Tuple(Vec<Pattern>, Span),
    Path {
        path: Path,
        args: Option<Vec<Pattern>>,
        span: Span,
    },
    Struct {
        path: Path,
        fields: Vec<(Ident, Option<Pattern>)>,
        rest: bool,
        span: Span,
    },
    /// `A..B` in patterns (range of paths)
    PathRange {
        lo: Path,
        hi: Path,
        span: Span,
    },
}

impl Pattern {
    pub fn span(&self) -> Span {
        match self {
            Pattern::Wild(s)
            | Pattern::Lit(_, s)
            | Pattern::Range { span: s, .. }
            | Pattern::Tuple(_, s)
            | Pattern::Path { span: s, .. }
            | Pattern::Struct { span: s, .. }
            | Pattern::PathRange { span: s, .. } => *s,
            Pattern::Ref(i) | Pattern::Own(i) | Pattern::Bind(i) => i.span,
        }
    }
}

// ---------------------------------------------------------------------------
// Items
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
pub struct UseDecl {
    pub path: Option<Path>,
    pub group: Vec<Ident>,
    pub hash: Option<String>,
    pub alias: Option<Ident>,
    pub eff: Option<EffectSet>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FieldDecl {
    pub attrs: Vec<Attr>,
    pub vis: Vis,
    pub name: Ident,
    pub ty: Type,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct StructDecl {
    pub name: Ident,
    pub generics: Generics,
    pub fields: Vec<FieldDecl>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct VariantDecl {
    pub attrs: Vec<Attr>,
    pub name: Ident,
    /// Tuple payload types. Named-variant fields are retained separately in
    /// `fields`; `payload_types` provides the flattened declaration order for
    /// type/ownership analysis.
    pub payload: Vec<Type>,
    pub fields: Vec<FieldDecl>,
    pub named: bool,
    pub span: Span,
}

impl VariantDecl {
    pub fn payload_types(&self) -> Vec<Type> {
        if self.named {
            self.fields.iter().map(|field| field.ty.clone()).collect()
        } else {
            self.payload.clone()
        }
    }

    pub fn is_named(&self) -> bool {
        self.named
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct EnumDecl {
    pub name: Ident,
    pub generics: Generics,
    pub variants: Vec<VariantDecl>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FnSig {
    pub name: Ident,
    pub generics: Generics,
    pub params: Vec<Param>,
    pub ret: Option<RetTy>,
    pub clauses: Clauses,
    pub body: Option<Block>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TraitItem {
    AssocType {
        name: Ident,
        generics: Generics,
        default: Option<Type>,
        span: Span,
    },
    Const(ConstDecl),
    Fn(FnSig),
    Lemma(LemmaDecl),
}

#[derive(Clone, Debug, PartialEq)]
pub struct TraitDecl {
    pub name: Ident,
    pub generics: Generics,
    pub supertraits: Vec<Bound>,
    pub clauses: Clauses,
    pub items: Vec<TraitItem>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ImplItem {
    Fn(FnDecl),
    Const(ConstDecl),
    AssocTypeDef { name: Ident, ty: Type, span: Span },
}

#[derive(Clone, Debug, PartialEq)]
pub struct ImplDecl {
    pub generics: Generics,
    pub trait_ref: Option<(Path, Vec<TypeArg>, Span)>,
    pub self_ty: Type,
    pub items: Vec<ImplItem>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ExternFn {
    pub attrs: Vec<Attr>,
    pub name: Ident,
    pub generics: Generics,
    pub params: Vec<Param>,
    pub ret: Option<RetTy>,
    pub clauses: Clauses,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ExternBlock {
    pub abi: String,
    pub attrs: Vec<Attr>,
    pub items: Vec<ExternFn>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ChorInfo {
    pub nodes: Vec<Ident>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FnDecl {
    pub name: Ident,
    pub generics: Generics,
    pub params: Vec<Param>,
    pub ret: Option<RetTy>,
    pub clauses: Clauses,
    pub body: Block,
    pub is_unsafe: bool,
    pub is_stream: bool,
    /// `stream fn` state parameters (§3.1 `StreamClauses`).
    pub state: Vec<Param>,
    /// `chor fn @nodes` (§9).
    pub chor: Option<ChorInfo>,
    /// `derived;` instead of a body: the body is the term the contract defines
    /// the result by (`ensures ret == e`), materialised by the expander.
    pub derived: bool,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct LemmaDecl {
    pub name: Ident,
    pub generics: Generics,
    pub params: Vec<Param>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub proof: Proof,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ConstDecl {
    pub name: Ident,
    pub ty: Type,
    pub value: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TypeAliasDecl {
    pub name: Ident,
    pub generics: Generics,
    pub ty: Type,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct OpaqueDecl {
    pub name: Ident,
    pub generics: Generics,
    pub repr: Option<Type>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ModDecl {
    pub name: Ident,
    pub items: Option<Vec<Item>>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum SyntaxAtom {
    Str(String),
    Ident(Ident),
    Group {
        alts: Vec<Vec<SyntaxAtom>>,
        repeat: Option<char>,
    },
    /// `$name:(atom)` — a named typed capture (§3.4): the name is the
    /// template hole `$name`, the inner atom fixes the fragment sort.
    Named {
        name: Ident,
        atom: Box<SyntaxAtom>,
    },
}

/// Where a `surface` may be invoked (§3.4): item position, expression
/// position, or either (the default for pattern rules).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum SurfaceContext {
    #[default]
    Any,
    Item,
    Expr,
}

/// How a named capture is bound (§3.4 `bind` clause): resolved by the
/// caller, introduced as a definition, or exported as public surface.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SurfaceBindMode {
    Caller,
    Def,
    Export,
}

#[derive(Clone, Debug, PartialEq)]
pub struct SurfaceBinding {
    pub name: Ident,
    pub mode: SurfaceBindMode,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct SurfacePatternRule {
    pub lhs: TokenTree,
    pub rhs: TokenTree,
    pub span: Span,
}

/// One grammar alternative inside a `surface` block (§3.4), with its optional
/// template (`=>` token tree binding `$1..$k` or `$name` to the captures).
#[derive(Clone, Debug, PartialEq)]
pub struct SyntaxAlt {
    pub atoms: Vec<SyntaxAtom>,
    pub template: Option<TokenTree>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct SyntaxRule {
    pub name: Ident,
    pub alts: Vec<SyntaxAlt>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct SurfaceDecl {
    pub name: Ident,
    pub context: SurfaceContext,
    pub pattern_rules: Vec<SurfacePatternRule>,
    pub productions: Vec<SyntaxRule>,
    pub bindings: Vec<SurfaceBinding>,
    /// `bound tokens <= N;` — the per-declaration expansion ceiling,
    /// on top of the global token budget.
    pub bound_tokens: Option<usize>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ItemKind {
    Use(UseDecl),
    Mod(ModDecl),
    TypeAlias(TypeAliasDecl),
    Const(ConstDecl),
    Struct(StructDecl),
    Enum(EnumDecl),
    Opaque(OpaqueDecl),
    Trait(TraitDecl),
    Impl(ImplDecl),
    Fn(FnDecl),
    Lemma(LemmaDecl),
    Extern(ExternBlock),
    Surface(SurfaceDecl),
    SurfaceInvoke {
        name: Ident,
        delim: Punct,
        tokens: Vec<TokenTree>,
        span: Span,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Item {
    pub attrs: Vec<Attr>,
    pub vis: Vis,
    pub kind: ItemKind,
    pub span: Span,
}

impl Item {
    pub fn has_attr(&self, name: &str) -> bool {
        self.attrs.iter().any(|a| a.name() == name)
    }
    pub fn name(&self) -> Option<String> {
        Some(match &self.kind {
            ItemKind::Use(_) | ItemKind::SurfaceInvoke { .. } => return None,
            ItemKind::Mod(m) => m.name.name.clone(),
            ItemKind::TypeAlias(t) => t.name.name.clone(),
            ItemKind::Const(c) => c.name.name.clone(),
            ItemKind::Struct(s) => s.name.name.clone(),
            ItemKind::Enum(e) => e.name.name.clone(),
            ItemKind::Opaque(o) => o.name.name.clone(),
            ItemKind::Trait(t) => t.name.name.clone(),
            ItemKind::Impl(i) => i.self_ty.describe(),
            ItemKind::Fn(f) => f.name.name.clone(),
            ItemKind::Lemma(l) => l.name.name.clone(),
            ItemKind::Extern(_) => return None,
            ItemKind::Surface(m) => m.name.name.clone(),
        })
    }
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Program {
    pub items: Vec<Item>,
}

/// A parsed source file together with its source-map index.
#[derive(Clone, Debug)]
pub struct SourceUnit {
    pub file: usize,
    pub program: Program,
}
