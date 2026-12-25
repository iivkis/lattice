//! A small Language Server Protocol endpoint for `lat lsp`.
//!
//! The server implements the part of LSP that is useful without a separate
//! language-client dependency: JSON-RPC framing, initialization, full-document
//! synchronization and diagnostics from the same compiler pipeline as `lat
//! check`. It deliberately does not advertise hover, completion or workspace
//! features it does not implement.

use crate::pipeline::{self, Analyzed, Options};
use lattice_tool::json::{json_array, json_object, line_col, Json};
use std::collections::BTreeMap;
use std::io::{BufRead, Write};

type Documents = BTreeMap<String, String>;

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
                            json_object(vec![("textDocumentSync", Json::Int(1))]),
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
    fn initialize_advertises_only_full_sync() {
        let (messages, _) = handle(&request("initialize", "{}"), &mut Documents::new());
        assert_eq!(messages.len(), 1);
        assert!(messages[0].contains("textDocumentSync"));
        assert!(!messages[0].contains("hoverProvider"));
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
