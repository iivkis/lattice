//! `lat mcp` (§13): one machine-readable JSON-RPC 2.0 contract over stdio.
//!
//! Only queries that are actually implemented are advertised by `tools/list`.
//! Anything else in §13 (`LIST_STDLIB`, `GET_SIGNATURE`, `GET_EXAMPLE`, …) is
//! absent from the list and answers with a JSON-RPC error — never with
//! invented data.

use crate::pipeline::{self, Options};
use lattice_tool::json::{json_array, json_diagnostic, json_object, Json};
use lattice_tool::mask::{self, OpcodeFamily, OpcodeMask};
use lattice_tool::stats::Stats;

/// The tools this build serves, in `tools/list` order.
const TOOLS: &[(&str, &str)] = &[
    (
        "CHECK",
        "diagnostics of `path` as the §13 `check --json` objects",
    ),
    (
        "GET_MASK",
        "opcode-family mask of `path`, or of the whole surface when omitted",
    ),
];

/// `--mask <file|surface>`: the opcode mask and its family names, once, on stdout.
pub fn mask_json(source: &str) -> Result<Json, String> {
    let (label, m) = if source == "surface" {
        let mut m = OpcodeMask::default();
        for f in OpcodeFamily::ALL {
            m.insert(f);
        }
        ("surface".to_string(), m)
    } else {
        let a = analyze(source)?;
        (source.to_string(), mask::opcode_mask(&a.core))
    };
    Ok(json_object(vec![
        ("source", Json::Str(label)),
        ("mask", Json::Str(m.hex())),
        (
            "opcode_families",
            json_array(m.names().iter().map(|n| Json::Str((*n).into())).collect()),
        ),
    ]))
}

/// `--stats <file>`: the program statistics object of §13.
pub fn stats_json(path: &str) -> Result<Json, String> {
    let a = analyze(path)?;
    Ok(Stats::of_program(&a.core).to_json())
}

fn analyze(path: &str) -> Result<pipeline::Analyzed, String> {
    pipeline::analyze_file(path, &Options::default())
        .map_err(|e| format!("lat mcp: cannot read `{path}`: {e}"))
}

fn rpc_result(id: Json, result: Json) -> Json {
    json_object(vec![
        ("jsonrpc", Json::Str("2.0".into())),
        ("id", id),
        ("result", result),
    ])
}

fn rpc_error(id: Json, code: i64, message: &str) -> Json {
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
}

fn get<'a>(v: &'a Json, key: &str) -> Option<&'a Json> {
    match v {
        Json::Obj(items) => items.iter().find(|(k, _)| k == key).map(|(_, x)| x),
        _ => None,
    }
}

fn text_of(v: &Json) -> Option<&str> {
    match v {
        Json::Str(s) => Some(s.as_str()),
        _ => None,
    }
}

/// A `tools/call` result: the payload travels as one text content item.
fn tool_result(payload: Json, is_error: bool) -> Json {
    json_object(vec![
        (
            "content",
            json_array(vec![json_object(vec![
                ("type", Json::Str("text".into())),
                ("text", Json::Str(payload.compact())),
            ])]),
        ),
        ("isError", Json::Bool(is_error)),
    ])
}

fn call_tool(name: &str, args: Option<&Json>) -> Result<Json, String> {
    let path = args.and_then(|a| get(a, "path")).and_then(text_of);
    match (name, path) {
        ("CHECK", Some(p)) => {
            let a = analyze(p)?;
            let items = a
                .diagnostics
                .iter()
                .map(|d| json_diagnostic(d, &a.path, &a.src))
                .collect();
            Ok(json_array(items))
        }
        ("CHECK", None) => Err("CHECK needs `path`".into()),
        ("GET_MASK", p) => mask_json(p.unwrap_or("surface")),
        (other, _) => Err(format!("unknown tool `{other}`")),
    }
}

/// Answer one request line. Notifications (no `id`) get no answer.
pub fn handle(line: &str) -> Option<String> {
    let Some(req) = Json::parse(line) else {
        return Some(rpc_error(Json::Null, -32700, "parse error").compact());
    };
    let id = get(&req, "id").cloned();
    let method = get(&req, "method").and_then(text_of).unwrap_or("");
    let params = get(&req, "params");
    let reply = |result: Json| id.clone().map(|i| rpc_result(i, result).compact());
    match method {
        "initialize" => reply(json_object(vec![
            ("protocolVersion", Json::Str("2024-11-05".into())),
            (
                "capabilities",
                json_object(vec![("tools", json_object(vec![]))]),
            ),
            (
                "serverInfo",
                json_object(vec![
                    ("name", Json::Str("lat".into())),
                    ("version", Json::Str(env!("CARGO_PKG_VERSION").into())),
                ]),
            ),
        ])),
        "tools/list" => reply(json_object(vec![(
            "tools",
            json_array(
                TOOLS
                    .iter()
                    .map(|(n, d)| {
                        json_object(vec![
                            ("name", Json::Str((*n).into())),
                            ("description", Json::Str((*d).into())),
                        ])
                    })
                    .collect(),
            ),
        )])),
        "tools/call" => {
            let name = params
                .and_then(|p| get(p, "name"))
                .and_then(text_of)
                .unwrap_or("");
            match call_tool(name, params.and_then(|p| get(p, "arguments"))) {
                Ok(payload) => reply(tool_result(payload, false)),
                Err(msg) => match id.clone() {
                    Some(i) => Some(rpc_error(i, -32602, &msg).compact()),
                    None => None,
                },
            }
        }
        // Lifecycle notifications and shutdown carry no result to send back.
        "notifications/initialized" | "exit" => None,
        "shutdown" => reply(Json::Null),
        other => match id {
            Some(i) => {
                Some(rpc_error(i, -32601, &format!("method not found: `{other}`")).compact())
            }
            None => None,
        },
    }
}

/// Serve requests from `input` until EOF, one JSON object per line.
pub fn serve(input: impl std::io::BufRead, mut out: impl std::io::Write) -> std::io::Result<()> {
    for line in input.lines() {
        let line = line?;
        if line.trim().is_empty() {
            continue;
        }
        if let Some(reply) = handle(&line) {
            writeln!(out, "{reply}")?;
            out.flush()?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn initialize_and_tools_list_name_only_implemented_queries() {
        let init = handle(r#"{"jsonrpc":"2.0","id":1,"method":"initialize"}"#).unwrap();
        assert!(init.contains("\"protocolVersion\""), "{init}");
        let list = handle(r#"{"jsonrpc":"2.0","id":2,"method":"tools/list"}"#).unwrap();
        assert!(
            list.contains("\"CHECK\"") && list.contains("\"GET_MASK\""),
            "{list}"
        );
        assert!(
            !list.contains("LIST_STDLIB"),
            "unimplemented query advertised: {list}"
        );
    }

    #[test]
    fn unknown_method_and_parse_errors_are_json_rpc_errors() {
        let e = handle(r#"{"jsonrpc":"2.0","id":3,"method":"nope"}"#).unwrap();
        assert!(e.contains("-32601"), "{e}");
        let p = handle("{broken").unwrap();
        assert!(p.contains("-32700"), "{p}");
    }

    #[test]
    fn notifications_get_no_answer() {
        assert_eq!(
            handle(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#),
            None
        );
    }

    #[test]
    fn the_surface_mask_lists_every_family() {
        let j = mask_json("surface").unwrap().compact();
        assert!(j.contains("\"opcode_families\":["), "{j}");
        assert!(j.contains("\"source\":\"surface\""), "{j}");
    }

    #[test]
    fn unimplemented_tool_is_an_error_not_data() {
        let r = handle(
            r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"LIST_STDLIB","arguments":{}}}"#,
        )
        .unwrap();
        assert!(r.contains("-32602") && r.contains("unknown tool"), "{r}");
    }
}
