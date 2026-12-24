//! A minimal, deterministic JSON writer (§13).
//!
//! Hand-rolled on purpose: the contract is *field order and spelling*, so a
//! general-purpose serialiser would be a liability, not a convenience.

/// A JSON value.
#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl Json {
    /// Render compactly (no spaces), which is the machine-readable form.
    pub fn compact(&self) -> String {
        let mut out = String::new();
        self.write(&mut out, None, 0);
        out
    }

    /// Render with two-space indentation, which is the form humans read.
    pub fn pretty(&self) -> String {
        let mut out = String::new();
        self.write(&mut out, Some(2), 0);
        out
    }

    fn write(&self, out: &mut String, indent: Option<usize>, depth: usize) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Int(i) => out.push_str(&i.to_string()),
            Json::Float(f) => {
                if f.is_finite() {
                    out.push_str(&format!("{f}"));
                } else {
                    out.push_str("null");
                }
            }
            Json::Str(s) => out.push_str(&json_string(s)),
            Json::Arr(items) => {
                if items.is_empty() {
                    out.push_str("[]");
                    return;
                }
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    if let Some(n) = indent {
                        out.push('\n');
                        out.push_str(&" ".repeat(n * (depth + 1)));
                    }
                    item.write(out, indent, depth + 1);
                }
                if let Some(n) = indent {
                    out.push('\n');
                    out.push_str(&" ".repeat(n * depth));
                }
                out.push(']');
            }
            Json::Obj(fields) => {
                if fields.is_empty() {
                    out.push_str("{}");
                    return;
                }
                out.push('{');
                for (i, (k, v)) in fields.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    if let Some(n) = indent {
                        out.push('\n');
                        out.push_str(&" ".repeat(n * (depth + 1)));
                    }
                    out.push_str(&json_string(k));
                    out.push(':');
                    if indent.is_some() {
                        out.push(' ');
                    }
                    v.write(out, indent, depth + 1);
                }
                if let Some(n) = indent {
                    out.push('\n');
                    out.push_str(&" ".repeat(n * depth));
                }
                out.push('}');
            }
        }
    }
}

/// Escape a string as JSON.
pub fn json_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Build an object from `(key, value)` pairs, preserving order.
pub fn json_object(fields: Vec<(&str, Json)>) -> Json {
    Json::Obj(
        fields
            .into_iter()
            .map(|(k, v)| (k.to_string(), v))
            .collect(),
    )
}

pub fn json_array(items: Vec<Json>) -> Json {
    Json::Arr(items)
}

/// The contract every diagnostic serialises to (§15.1).
/// 1-based line and column of `offset` in `src`.
///
/// The CEGSS line names a line number, so the tool counts characters instead of
/// trusting a byte offset some stage happened to record.
pub fn line_col(src: &str, offset: u32) -> (u32, u32) {
    let mut line = 1u32;
    let mut col = 1u32;
    for (i, ch) in src.char_indices() {
        if i >= offset as usize {
            break;
        }
        if ch == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    (line, col)
}

/// The `lat check --json` shape (§13): code, subcode, span with line/columns,
/// message, goal, counterexample, residual, cert_ref.
pub fn json_diagnostic(d: &lattice_ast::Diagnostic, path: &str, src: &str) -> Json {
    let (line, col) = line_col(src, d.span.start);
    let (end_line, end_col) = line_col(src, d.span.end);
    json_object(vec![
        ("code", Json::Str(d.code.code().to_string())),
        (
            "subcode",
            match d.subcode {
                Some(s) => Json::Str(s.to_string()),
                None => Json::Null,
            },
        ),
        (
            "span",
            json_object(vec![
                ("file", Json::Str(path.to_string())),
                ("line", Json::Int(line as i64)),
                ("col", Json::Int(col as i64)),
                ("end_line", Json::Int(end_line as i64)),
                ("end_col", Json::Int(end_col as i64)),
            ]),
        ),
        ("message", Json::Str(d.message.clone())),
        (
            "goal",
            match &d.goal {
                Some(g) => Json::Str(g.clone()),
                None => Json::Null,
            },
        ),
        (
            "counterexample",
            match &d.counterexample {
                Some(c) => Json::Str(c.clone()),
                None => Json::Null,
            },
        ),
        (
            "residual",
            match &d.residual {
                Some(r) => Json::Str(r.clone()),
                None => Json::Null,
            },
        ),
        (
            "cert_ref",
            match &d.cert_ref {
                Some(r) => Json::Str(r.clone()),
                None => Json::Null,
            },
        ),
    ])
}

/// The CEGSS line (§15.1), one line, meant for a terminal or a log:
/// `◄ ⚠ REJECT f.lat:3 [E4004/BOUNDS]: index < len | CE: i=4, len=4`.
pub fn cegss(d: &lattice_ast::Diagnostic, path: &str, src: &str) -> String {
    let (line, _) = line_col(src, d.span.start);
    let label = match d.subcode {
        Some(s) => format!("{}/{}", d.code.code(), s),
        None => d.code.code().to_string(),
    };
    let goal = d
        .goal
        .clone()
        .unwrap_or_else(|| d.message.replace('\n', " "));
    let ce = d
        .counterexample
        .clone()
        .or_else(|| d.residual.clone())
        .unwrap_or_else(|| "-".into());
    format!("\u{25c4} \u{26a0} REJECT {path}:{line} [{label}]: {goal} | CE: {ce}")
}

impl Json {
    /// Parse a compact arbitrary JSON value (for JSON-RPC requests in `mcp`/`lsp`).
    /// No panics on malformed input: a syntax error is `None`.
    pub fn parse(text: &str) -> Option<Json> {
        let b = text.as_bytes();
        let mut i = 0;
        let v = parse_json(b, &mut i)?;
        skip_ws(b, &mut i);
        if i == b.len() {
            Some(v)
        } else {
            None
        }
    }
}

fn skip_ws(b: &[u8], i: &mut usize) {
    while *i < b.len() && matches!(b[*i], b' ' | b'\n' | b'\r' | b'\t') {
        *i += 1;
    }
}

fn parse_json(b: &[u8], i: &mut usize) -> Option<Json> {
    skip_ws(b, i);
    let c = *b.get(*i)?;
    match c {
        b'{' => {
            *i += 1;
            let mut items = Vec::new();
            skip_ws(b, i);
            if b.get(*i) == Some(&b'}') {
                *i += 1;
                return Some(Json::Obj(items));
            }
            loop {
                skip_ws(b, i);
                let key = parse_str(b, i)?;
                skip_ws(b, i);
                if b.get(*i) != Some(&b':') {
                    return None;
                }
                *i += 1;
                let val = parse_json(b, i)?;
                items.push((key, val));
                skip_ws(b, i);
                match b.get(*i) {
                    Some(b',') => *i += 1,
                    Some(b'}') => {
                        *i += 1;
                        return Some(Json::Obj(items));
                    }
                    _ => return None,
                }
            }
        }
        b'[' => {
            *i += 1;
            let mut items = Vec::new();
            skip_ws(b, i);
            if b.get(*i) == Some(&b']') {
                *i += 1;
                return Some(Json::Arr(items));
            }
            loop {
                items.push(parse_json(b, i)?);
                skip_ws(b, i);
                match b.get(*i) {
                    Some(b',') => *i += 1,
                    Some(b']') => {
                        *i += 1;
                        return Some(Json::Arr(items));
                    }
                    _ => return None,
                }
            }
        }
        b'"' => Some(Json::Str(parse_str(b, i)?)),
        b't' if b.get(*i..*i + 4) == Some(b"true") => {
            *i += 4;
            Some(Json::Bool(true))
        }
        b'f' if b.get(*i..*i + 5) == Some(b"false") => {
            *i += 5;
            Some(Json::Bool(false))
        }
        b'n' if b.get(*i..*i + 4) == Some(b"null") => {
            *i += 4;
            Some(Json::Null)
        }
        _ => {
            let start = *i;
            while *i < b.len() && matches!(b[*i], b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9') {
                *i += 1;
            }
            let tok = std::str::from_utf8(&b[start..*i]).ok()?;
            if tok.contains('.') || tok.contains('e') || tok.contains('E') {
                Some(Json::Float(tok.parse().ok()?))
            } else {
                Some(Json::Int(tok.parse().ok()?))
            }
        }
    }
}

fn parse_str(b: &[u8], i: &mut usize) -> Option<String> {
    if b.get(*i) != Some(&b'"') {
        return None;
    }
    *i += 1;
    let mut out = String::new();
    while *i < b.len() {
        let c = b[*i];
        *i += 1;
        match c {
            b'"' => return Some(out),
            b'\\' => {
                let e = *b.get(*i)?;
                *i += 1;
                match e {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let h = std::str::from_utf8(b.get(*i..*i + 4)?).ok()?;
                        let cp = u32::from_str_radix(h, 16).ok()?;
                        out.push(char::from_u32(cp)?);
                        *i += 4;
                    }
                    _ => return None,
                }
            }
            _ => out.push(char::from_u32(c as u32)?),
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_round_trip_and_malformed_input() {
        let s = r#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"GET_MASK"}}"#;
        let v = Json::parse(s).unwrap();
        assert_eq!(v.compact(), s);
        assert_eq!(Json::parse("{broken"), None);
        assert_eq!(Json::parse(""), None);
    }
    use super::*;
    use lattice_ast::diag::{Diagnostic, ErrorCode};
    use lattice_ast::Span;

    #[test]
    fn objects_keep_field_order() {
        let j = json_object(vec![("b", Json::Int(1)), ("a", Json::Int(2))]);
        assert_eq!(j.compact(), r#"{"b":1,"a":2}"#);
    }

    #[test]
    fn strings_are_escaped() {
        assert_eq!(json_string("a\"b\\c\n"), r#""a\"b\\c\n""#);
        assert_eq!(json_string("\u{1}"), r#""\u0001""#);
    }

    #[test]
    fn pretty_printing_is_stable() {
        let j = json_object(vec![("x", json_array(vec![Json::Bool(true), Json::Null]))]);
        assert_eq!(j.pretty(), "{\n  \"x\": [\n    true,\n    null\n  ]\n}");
    }

    #[test]
    fn line_and_column_are_one_based() {
        let src = "ab\ncde\n";
        assert_eq!(line_col(src, 0), (1, 1));
        assert_eq!(line_col(src, 3), (2, 1));
        assert_eq!(line_col(src, 5), (2, 3));
        // Past the end is clamped to the last column, never a panic.
        assert_eq!(line_col(src, 99), (3, 1));
    }

    #[test]
    fn diagnostics_have_the_contract_shape() {
        let src = "fn f() {\n  x\n}\n";
        let d =
            Diagnostic::new(ErrorCode::Type, Span::new(11, 12), "mismatch").with_subcode("TYPE");
        let j = json_diagnostic(&d, "f.lat", src).compact();
        assert!(
            j.starts_with(
                r#"{"code":"E2001","subcode":"TYPE","span":{"file":"f.lat","line":2,"col":3"#
            ),
            "{j}"
        );
        assert!(j.contains(r#""message":"mismatch""#), "{j}");
        assert!(j.ends_with(r#""cert_ref":null}"#), "{j}");
    }

    #[test]
    fn cegss_is_one_line_with_goal_and_ce() {
        let src = "fn f() { x }";
        let mut d = Diagnostic::new(ErrorCode::Bounds, Span::new(9, 10), "index out of range");
        d.goal = Some("i < len".into());
        d.counterexample = Some("i=4, len=4".into());
        let line = cegss(&d, "f.lat", src);
        assert_eq!(
            line,
            "\u{25c4} \u{26a0} REJECT f.lat:1 [E4004]: i < len | CE: i=4, len=4"
        );
        assert!(!line.ends_with('\n'));
    }

    #[test]
    fn cegss_falls_back_to_the_message() {
        let d = Diagnostic::new(ErrorCode::Lex, Span::new(0, 1), "bad\nthing");
        let line = cegss(&d, "f.lat", "x");
        assert!(line.ends_with("| CE: -"), "{line}");
        assert!(!line.contains('\n'), "{line}");
    }
}

