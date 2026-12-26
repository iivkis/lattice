//! A small Language Server Protocol endpoint for `lat lsp`.
//!
//! The server implements the part of LSP that is useful without a separate
//! language-client dependency: JSON-RPC framing, initialization, full-document
//! synchronization, diagnostics, hover and completion from the same compiler
//! pipeline as `lat check`. Workspace features are deliberately not advertised.

use crate::pipeline::{self, Analyzed, Options};
use lattice_tool::json::{json_array, json_object, line_col, Json};
use std::collections::BTreeMap;
use std::io::{BufRead, Write};

type Documents = BTreeMap<String, String>;

#[derive(Clone, Debug)]
struct Symbol {
    name: String,
    kind: &'static str,
    detail: String,
}

fn insert_symbol(
    symbols: &mut BTreeMap<String, Vec<Symbol>>,
    module: &[String],
    name: &str,
    kind: &'static str,
    detail: String,
) {
    let qualified = if module.is_empty() {
        name.to_string()
    } else {
        format!("{}::{name}", module.join("::"))
    };
    let symbol = Symbol {
        name: name.to_string(),
        kind,
        detail,
    };
    if qualified != name {
        symbols.entry(qualified).or_default().push(symbol.clone());
    }
    // Unqualified lookup is useful for the common single-file case. Keep all
    // candidates so an ambiguous hover never silently picks a different item.
    symbols.entry(name.to_string()).or_default().push(symbol);
}

fn param_text(param: &lattice_ast::surface::Param) -> String {
    use lattice_ast::surface::ParamKind;
    match &param.kind {
        ParamKind::Named { name, ty, .. } => format!("{}: {}", name.name, ty.describe()),
        ParamKind::SelfValue => "self".to_string(),
        ParamKind::SelfRef { mutable } => {
            if *mutable { "&mut self".to_string() } else { "&self".to_string() }
        }
        ParamKind::AttrOnly(_) => String::new(),
    }
}

fn ret_text(ret: Option<&lattice_ast::surface::RetTy>) -> String {
    let Some(ret) = ret else {
        return "()".to_string();
    };
    ret.components
        .iter()
        .map(|component| match &component.name {
            Some(name) => format!("{}: {}", name.name, component.ty.describe()),
            None => component.ty.describe(),
        })
        .collect::<Vec<_>>()
        .join(", ")
}

fn function_detail(
    name: &str,
    params: &[lattice_ast::surface::Param],
    ret: Option<&lattice_ast::surface::RetTy>,
) -> String {
    let params = params
        .iter()
        .map(param_text)
        .filter(|p| !p.is_empty())
        .collect::<Vec<_>>()
        .join(", ");
    format!("fn {name}({params}) -> {}", ret_text(ret))
}

fn index_items(
    items: &[lattice_ast::surface::Item],
    module: &mut Vec<String>,
    symbols: &mut BTreeMap<String, Vec<Symbol>>,
) {
    use lattice_ast::surface::ItemKind;
    for item in items {
        match &item.kind {
            ItemKind::Fn(function) => insert_symbol(
                symbols,
                module,
                &function.name.name,
                "function",
                function_detail(
                    &function.name.name,
                    &function.params,
                    function.ret.as_ref(),
                ),
            ),
            ItemKind::Struct(structure) => {
                let fields = structure
                    .fields
                    .iter()
                    .map(|field| format!("{}: {}", field.name.name, field.ty.describe()))
                    .collect::<Vec<_>>()
                    .join(", ");
                insert_symbol(
                    symbols,
                    module,
                    &structure.name.name,
                    "struct",
                    format!("struct {} {{ {fields} }}", structure.name.name),
                );
            }
            ItemKind::Enum(enumeration) => {
                let variants = enumeration
                    .variants
                    .iter()
                    .map(|variant| variant.name.name.clone())
                    .collect::<Vec<_>>()
                    .join(", ");
                insert_symbol(
                    symbols,
                    module,
                    &enumeration.name.name,
                    "enum",
                    format!("enum {} {{ {variants} }}", enumeration.name.name),
                );
            }
            ItemKind::TypeAlias(alias) => insert_symbol(
                symbols,
                module,
                &alias.name.name,
                "type",
                format!("type {} = {}", alias.name.name, alias.ty.describe()),
            ),
            ItemKind::Opaque(opaque) => insert_symbol(
                symbols,
                module,
                &opaque.name.name,
                "type",
                format!("opaque type {}", opaque.name.name),
            ),
            ItemKind::Const(constant) => insert_symbol(
                symbols,
                module,
                &constant.name.name,
                "constant",
                format!(
                    "const {}: {}",
                    constant.name.name,
                    constant.ty.describe()
                ),
            ),
            ItemKind::Trait(trait_decl) => insert_symbol(
                symbols,
                module,
                &trait_decl.name.name,
                "trait",
                format!("trait {}", trait_decl.name.name),
            ),
            ItemKind::Mod(mod_decl) => {
                insert_symbol(
                    symbols,
                    module,
                    &mod_decl.name.name,
                    "module",
                    format!("mod {}", mod_decl.name.name),
                );
                if let Some(inner) = &mod_decl.items {
                    module.push(mod_decl.name.name.clone());
                    index_items(inner, module, symbols);
                    module.pop();
                }
            }
            ItemKind::Impl(impl_decl) => {
                let self_name = impl_decl.self_ty.describe();
                for impl_item in &impl_decl.items {
                    match impl_item {
                        lattice_ast::surface::ImplItem::Fn(function) => {
                            let detail = function_detail(
                                &function.name.name,
                                &function.params,
                                function.ret.as_ref(),
                            );
                            insert_symbol(
                                symbols,
                                module,
                                &format!("{self_name}::{}", function.name.name),
                                "function",
                                detail,
                            );
                        }
                        lattice_ast::surface::ImplItem::Const(constant) => insert_symbol(
                            symbols,
                            module,
                            &format!("{self_name}::{}", constant.name.name),
                            "constant",
                            format!(
                                "const {}: {}",
                                constant.name.name,
                                constant.ty.describe()
                            ),
                        ),
                        lattice_ast::surface::ImplItem::AssocTypeDef { name, ty, .. } => {
                            insert_symbol(
                                symbols,
                                module,
                                &format!("{self_name}::{}", name.name),
                                "type",
                                format!("type {} = {}", name.name, ty.describe()),
                            );
                        }
                    }
                }
            }
            ItemKind::Extern(extern_block) => {
                for function in &extern_block.items {
                    insert_symbol(
                        symbols,
                        module,
                        &function.name.name,
                        "function",
                        function_detail(
                            &function.name.name,
                            &function.params,
                            function.ret.as_ref(),
                        ),
                    );
                }
            }
            _ => {}
        }
    }
}

fn symbol_index(a: &Analyzed) -> BTreeMap<String, Vec<Symbol>> {
    let mut symbols = BTreeMap::new();
    if let Some(expansion) = &a.expansion {
        index_items(&expansion.items, &mut Vec::new(), &mut symbols);
    } else {
        // A parse error can discard the expansion. Core functions still give
        // the editor useful completion/hover information in that state.
        for function in &a.core.functions {
            let params = function
                .params
                .iter()
                .map(|param| format!("{}: {}", param.name, param.ty.describe()))
                .collect::<Vec<_>>()
                .join(", ");
            let returns = function
                .rets
                .iter()
                .map(|ty| ty.describe())
                .collect::<Vec<_>>()
                .join(", ");
            insert_symbol(
                &mut symbols,
                &[],
                &function.name,
                "function",
                format!("fn {}({params}) -> ({returns})", function.name),
            );
        }
    }
    symbols
}

fn position_offset(src: &str, line: u32, character: u32) -> usize {
    let mut current_line = 0u32;
    let mut current_character = 0u32;
    for (offset, ch) in src.char_indices() {
        if current_line == line && current_character == character {
            return offset;
        }
        if ch == '\n' {
            current_line += 1;
            current_character = 0;
        } else {
            current_character += 1;
        }
    }
    src.len()
}

fn identifier_at(src: &str, offset: usize) -> Option<(usize, usize, String)> {
    let bytes = src.as_bytes();
    let is_ident = |b: u8| b == b'_' || b.is_ascii_alphanumeric();
    let mut cursor = offset.min(bytes.len());
    if cursor == bytes.len() || (cursor > 0 && !is_ident(bytes[cursor])) {
        if cursor > 0 && is_ident(bytes[cursor - 1]) {
            cursor -= 1;
        } else {
            return None;
        }
    }
    if cursor >= bytes.len() || !is_ident(bytes[cursor]) {
        return None;
    }
    let mut start = cursor;
    while start > 0 && is_ident(bytes[start - 1]) {
        start -= 1;
    }
    let mut end = cursor + 1;
    while end < bytes.len() && is_ident(bytes[end]) {
        end += 1;
    }
    Some((start, end, src[start..end].to_string()))
}

fn lsp_range(src: &str, start: usize, end: usize) -> Json {
    let (start_line, start_col) = line_col(src, start as u32);
    let (end_line, end_col) = line_col(src, end as u32);
    json_object(vec![
        (
            "start",
            json_object(vec![
                ("line", Json::Int(start_line as i64 - 1)),
                ("character", Json::Int(start_col as i64 - 1)),
            ]),
        ),
        (
            "end",
            json_object(vec![
                ("line", Json::Int(end_line as i64 - 1)),
                ("character", Json::Int(end_col as i64 - 1)),
            ]),
        ),
    ])
}

fn field<'a>(value: &'a Json, key: &str) -> Option<&'a Json> {
    match value {
        Json::Obj(items) => items.iter().find(|(k, _)| k == key).map(|(_, v)| v),
        _ => None,
    }
}

fn text(value: &Json) -> Option<&str> {
    match value {
        Json::Str(s) => Some(s),
        _ => None,
    }
}

fn result(id: Json, value: Json) -> String {
    json_object(vec![
        ("jsonrpc", Json::Str("2.0".into())),
        ("id", id),
        ("result", value),
    ])
    .compact()
}

fn error(id: Json, code: i64, message: impl Into<String>) -> String {
    json_object(vec![
        ("jsonrpc", Json::Str("2.0".into())),
        ("id", id),
        (
            "error",
            json_object(vec![
                ("code", Json::Int(code)),
                ("message", Json::Str(message.into())),
            ]),
        ),
    ])
    .compact()
}

fn notification(method: &str, params: Json) -> String {
    json_object(vec![
        ("jsonrpc", Json::Str("2.0".into())),
        ("method", Json::Str(method.into())),
        ("params", params),
    ])
    .compact()
}

fn source_path(uri: &str) -> &str {
    uri.strip_prefix("file://").unwrap_or(uri)
}

fn diagnostics(a: &Analyzed) -> Json {
    json_array(
        a.diagnostics
            .iter()
            .map(|d| {
                let (start_line, start_col) = line_col(&a.src, d.span.start);
                let (end_line, end_col) = line_col(&a.src, d.span.end);
                json_object(vec![
                    (
                        "range",
                        json_object(vec![
                            (
                                "start",
                                json_object(vec![
                                    ("line", Json::Int(start_line as i64 - 1)),
                                    ("character", Json::Int(start_col as i64 - 1)),
                                ]),
                            ),
                            (
                                "end",
                                json_object(vec![
                                    ("line", Json::Int(end_line as i64 - 1)),
                                    ("character", Json::Int(end_col as i64 - 1)),
                                ]),
                            ),
                        ]),
                    ),
                    ("severity", Json::Int(1)),
                    ("code", Json::Str(d.code.code().into())),
                    ("source", Json::Str("lattice".into())),
                    ("message", Json::Str(d.message.clone())),
                ])
            })
            .collect(),
    )
}

fn analyze_uri(uri: &str, documents: &Documents) -> Result<Analyzed, String> {
    if let Some(src) = documents.get(uri) {
        return Ok(pipeline::analyze(
            source_path(uri),
            src,
            &Options::default(),
        ));
    }
    let path = source_path(uri);
    let src = std::fs::read_to_string(path).map_err(|e| format!("cannot read `{path}`: {e}"))?;
    Ok(pipeline::analyze(path, &src, &Options::default()))
}

fn publish(uri: &str, a: &Analyzed) -> String {
    notification(
        "textDocument/publishDiagnostics",
        json_object(vec![
            ("uri", Json::Str(uri.into())),
            ("diagnostics", diagnostics(a)),
        ]),
    )
}

/// Handle one already decoded JSON-RPC request. The boolean says whether the
/// transport should exit after writing the returned messages.
fn handle(request: &Json, documents: &mut Documents) -> (Vec<String>, bool) {
    let id = field(request, "id").cloned();
    let method = field(request, "method").and_then(text).unwrap_or("");
    let params = field(request, "params");
    let mut messages = Vec::new();
    match method {
        "initialize" => {
            if let Some(id) = id {
                messages.push(result(
                    id,
                    json_object(vec![
                        (
                            "capabilities",
                            json_object(vec![
                                ("textDocumentSync", Json::Int(1)),
                                ("hoverProvider", Json::Bool(true)),
                                (
                                    "completionProvider",
                                    json_object(vec![(
                                        "triggerCharacters",
                                        json_array(vec![
                                            Json::Str(".".into()),
                                            Json::Str(":".into()),
                                        ]),
                                    )]),
                                ),
                            ]),
                        ),
                        (
                            "serverInfo",
                            json_object(vec![
                                ("name", Json::Str("lat".into())),
                                ("version", Json::Str(env!("CARGO_PKG_VERSION").into())),
                            ]),
                        ),
                    ]),
                ));
            }
        }
        "initialized"
        | "notifications/initialized"
        | "workspace/didChangeConfiguration"
        | "textDocument/didClose"
        | "textDocument/willSave"
        | "textDocument/didSave" => {}
        "textDocument/didOpen" | "textDocument/didChange" => {
            let Some(doc) = params.and_then(|p| field(p, "textDocument")) else {
                if let Some(id) = id {
                    messages.push(error(id, -32602, "missing textDocument"));
                }
                return (messages, false);
            };
            let uri = field(doc, "uri").and_then(text);
            let mut source = field(doc, "text").and_then(text);
            if method == "textDocument/didChange" {
                source = params
                    .and_then(|p| field(p, "contentChanges"))
                    .and_then(|changes| match changes {
                        Json::Arr(items) => items.first(),
                        _ => None,
                    })
                    .and_then(|change| field(change, "text"))
                    .and_then(text);
            }
            let (Some(uri), Some(source)) = (uri, source) else {
                if let Some(id) = id {
                    messages.push(error(id, -32602, "missing document URI or text"));
                }
                return (messages, false);
            };
            let uri = uri.to_string();
            documents.insert(uri.clone(), source.to_string());
            match analyze_uri(&uri, documents) {
                Ok(a) => messages.push(publish(&uri, &a)),
                Err(message) => {
                    if let Some(id) = id {
                        messages.push(error(id, -32603, message));
                    }
                }
            }
        }
        "textDocument/hover" => {
            let uri = params
                .and_then(|p| field(p, "textDocument"))
                .and_then(|d| field(d, "uri"))
                .and_then(text);
            let position = params.and_then(|p| field(p, "position"));
            let line = position
                .and_then(|p| field(p, "line"))
                .and_then(|v| match v {
                    Json::Int(n) => Some(*n as u32),
                    _ => None,
                });
            let character = position
                .and_then(|p| field(p, "character"))
                .and_then(|v| match v {
                    Json::Int(n) => Some(*n as u32),
                    _ => None,
                });
            let (Some(uri), Some(line), Some(character)) = (uri, line, character) else {
                if let Some(id) = id {
                    messages.push(error(id, -32602, "missing textDocument.uri or position"));
                }
                return (messages, false);
            };
            match analyze_uri(uri, documents) {
                Ok(a) => {
                    let offset = position_offset(&a.src, line, character);
                    let Some((start, end, word)) = identifier_at(&a.src, offset) else {
                        if let Some(id) = id {
                            messages.push(result(id, Json::Null));
                        }
                        return (messages, false);
                    };
                    let symbols = symbol_index(&a);
                    let mut candidates = symbols.get(&word).cloned().unwrap_or_default();
                    if candidates.is_empty() {
                        candidates = symbols
                            .values()
                            .flatten()
                            .filter(|symbol| {
                                symbol.name.rsplit("::").next() == Some(word.as_str())
                            })
                            .cloned()
                            .collect();
                    }
                    candidates.sort_by(|a, b| a.detail.cmp(&b.detail));
                    candidates.dedup_by(|a, b| a.detail == b.detail);
                    if let Some(id) = id {
                        if candidates.len() != 1 {
                            messages.push(result(id, Json::Null));
                        } else {
                            let symbol = &candidates[0];
                            messages.push(result(
                                id,
                                json_object(vec![
                                    (
                                        "contents",
                                        json_object(vec![
                                            ("kind", Json::Str("markdown".into())),
                                            (
                                                "value",
                                                Json::Str(format!("```lat\n{}\n```", symbol.detail)),
                                            ),
                                        ]),
                                    ),
                                    ("range", lsp_range(&a.src, start, end)),
                                ]),
                            ));
                        }
                    }
                }
                Err(message) => {
                    if let Some(id) = id {
                        messages.push(error(id, -32603, message));
                    }
                }
            }
        }
        "textDocument/completion" => {
            let uri = params
                .and_then(|p| field(p, "textDocument"))
                .and_then(|d| field(d, "uri"))
                .and_then(text);
            let position = params.and_then(|p| field(p, "position"));
            let line = position
                .and_then(|p| field(p, "line"))
                .and_then(|v| match v {
                    Json::Int(n) => Some(*n as u32),
                    _ => None,
                });
            let character = position
                .and_then(|p| field(p, "character"))
                .and_then(|v| match v {
                    Json::Int(n) => Some(*n as u32),
                    _ => None,
                });
            let (Some(uri), Some(line), Some(character)) = (uri, line, character) else {
                if let Some(id) = id {
                    messages.push(error(id, -32602, "missing textDocument.uri or position"));
                }
                return (messages, false);
            };
            match analyze_uri(uri, documents) {
                Ok(a) => {
                    let offset = position_offset(&a.src, line, character);
                    let prefix = identifier_at(&a.src, offset)
                        .map(|(start, _, _)| a.src[start..offset.min(a.src.len())].to_string())
                        .unwrap_or_default();
                    let symbols = symbol_index(&a);
                    let mut items = BTreeMap::<String, Symbol>::new();
                    for symbol in symbols.values().flatten() {
                        if symbol.name.starts_with(&prefix) {
                            items
                                .entry(symbol.name.clone())
                                .or_insert_with(|| symbol.clone());
                        }
                    }
                    for keyword in [
                        "fn", "let", "pub", "struct", "enum", "trait", "impl", "mod", "use",
                        "match", "if", "else", "while", "for", "in", "return", "true", "false",
                    ] {
                        if keyword.starts_with(&prefix) {
                            items.entry(keyword.to_string()).or_insert_with(|| Symbol {
                                name: keyword.to_string(),
                                kind: "keyword",
                                detail: keyword.to_string(),
                            });
                        }
                    }
                    if let Some(id) = id {
                        let completion_kind = |kind: &str| match kind {
                            "function" => 3,
                            "keyword" => 14,
                            "struct" => 23,
                            "enum" => 13,
                            "type" => 22,
                            "module" => 9,
                            _ => 6,
                        };
                        messages.push(result(
                            id,
                            Json::Arr(
                                items
                                    .values()
                                    .map(|symbol| {
                                        json_object(vec![
                                            ("label", Json::Str(symbol.name.clone())),
                                            (
                                                "kind",
                                                Json::Int(completion_kind(symbol.kind) as i64),
                                            ),
                                            ("detail", Json::Str(symbol.detail.clone())),
                                        ])
                                    })
                                    .collect(),
                            ),
                        ));
                    }
                }
                Err(message) => {
                    if let Some(id) = id {
                        messages.push(error(id, -32603, message));
                    }
                }
            }
        }
        "textDocument/diagnostic" => {
            let uri = params
                .and_then(|p| field(p, "textDocument"))
                .and_then(|d| field(d, "uri"))
                .and_then(text);
            match uri {
                Some(uri) => match analyze_uri(uri, documents) {
                    Ok(a) => {
                        if let Some(id) = id {
                            messages.push(result(
                                id,
                                json_object(vec![
                                    ("kind", Json::Str("full".into())),
                                    ("items", diagnostics(&a)),
                                ]),
                            ));
                        }
                    }
                    Err(message) => {
                        if let Some(id) = id {
                            messages.push(error(id, -32603, message));
                        }
                    }
                },
                None => {
                    if let Some(id) = id {
                        messages.push(error(id, -32602, "missing textDocument.uri"));
                    }
                }
            }
        }
        "shutdown" => {
            if let Some(id) = id {
                messages.push(result(id, Json::Null));
            }
        }
        "exit" => return (messages, true),
        other => {
            if let Some(id) = id {
                messages.push(error(id, -32601, format!("method not found: `{other}`")));
            }
        }
    }
    (messages, false)
}

fn write_message(out: &mut impl Write, body: &str) -> std::io::Result<()> {
    write!(out, "Content-Length: {}\r\n\r\n{}", body.len(), body)?;
    out.flush()
}

/// Serve LSP's `Content-Length` framed JSON-RPC messages until EOF or `exit`.
pub fn serve(input: impl BufRead, mut out: impl Write) -> std::io::Result<()> {
    let mut input = input;
    let mut documents = Documents::new();
    loop {
        let mut content_length = None;
        loop {
            let mut line = String::new();
            if input.read_line(&mut line)? == 0 {
                return Ok(());
            }
            if line == "\n" || line == "\r\n" {
                break;
            }
            if let Some((name, value)) = line.split_once(':') {
                if name.eq_ignore_ascii_case("Content-Length") {
                    content_length = value.trim().parse::<usize>().ok();
                }
            }
        }
        let Some(len) = content_length else {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "LSP message has no valid Content-Length header",
            ));
        };
        let mut body = vec![0u8; len];
        input.read_exact(&mut body)?;
        let body = String::from_utf8(body).map_err(|_| {
            std::io::Error::new(std::io::ErrorKind::InvalidData, "LSP body is not UTF-8")
        })?;
        let request = match Json::parse(&body) {
            Some(request) => request,
            None => {
                write_message(&mut out, &error(Json::Null, -32700, "parse error"))?;
                continue;
            }
        };
        let (messages, exit) = handle(&request, &mut documents);
        for message in messages {
            write_message(&mut out, &message)?;
        }
        if exit {
            return Ok(());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn request(method: &str, params: &str) -> Json {
        Json::parse(&format!(
            r#"{{"jsonrpc":"2.0","id":1,"method":"{method}","params":{params}}}"#
        ))
        .unwrap()
    }

    #[test]
    fn initialize_advertises_sync_hover_and_completion() {
        let (messages, _) = handle(&request("initialize", "{}"), &mut Documents::new());
        assert_eq!(messages.len(), 1);
        assert!(messages[0].contains("textDocumentSync"));
        assert!(messages[0].contains("hoverProvider"));
        assert!(messages[0].contains("completionProvider"));
    }

    #[test]
    fn hover_and_completion_use_the_open_document() {
        let source = "pub fn add(a: u64, b: u64) -> u64 { a + b }\npub fn main() -> u64 { add(1, 2) }\n";
        let uri = "file:///tmp/hover.lat";
        let mut documents = Documents::new();
        documents.insert(uri.to_string(), source.to_string());
        let hover = request(
            "textDocument/hover",
            r#"{"textDocument":{"uri":"file:///tmp/hover.lat"},"position":{"line":0,"character":7}}"#,
        );
        let (messages, _) = handle(&hover, &mut documents);
        assert_eq!(messages.len(), 1);
        assert!(messages[0].contains("fn add"), "{}", messages[0]);

        let completion = request(
            "textDocument/completion",
            r#"{"textDocument":{"uri":"file:///tmp/hover.lat"},"position":{"line":2,"character":0}}"#,
        );
        let (messages, _) = handle(&completion, &mut documents);
        assert_eq!(messages.len(), 1);
        assert!(messages[0].contains("\"label\":\"add\""), "{}", messages[0]);
        assert!(messages[0].contains("\"label\":\"main\""), "{}", messages[0]);
    }

    #[test]
    fn did_open_publishes_compiler_diagnostics() {
        let mut documents = Documents::new();
        let open = request(
            "textDocument/didOpen",
            r#"{"textDocument":{"uri":"file:///tmp/bad.lat","text":"fn f( {"}}"#,
        );
        let (messages, _) = handle(&open, &mut documents);
        assert_eq!(messages.len(), 1);
        assert!(messages[0].contains("publishDiagnostics"));
        assert!(messages[0].contains("E1002"));
    }

    #[test]
    fn framing_round_trip_and_exit() {
        let initialize = r#"{"jsonrpc":"2.0","id":1,"method":"initialize"}"#;
        let exit = r#"{"jsonrpc":"2.0","method":"exit"}"#;
        let input = format!(
            "Content-Length: {}\r\n\r\n{}Content-Length: {}\r\n\r\n{}",
            initialize.len(),
            initialize,
            exit.len(),
            exit
        );
        let mut output = Vec::new();
        serve(std::io::Cursor::new(input), &mut output).unwrap();
        let output = String::from_utf8(output).unwrap();
        assert!(output.contains("Content-Length:"));
        assert!(output.contains("textDocumentSync"));
    }
}
