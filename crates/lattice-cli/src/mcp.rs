//! `lat mcp` (§13): one machine-readable JSON-RPC 2.0 contract over stdio.
//!
//! Only queries that are actually implemented are advertised by `tools/list`.
//! Anything else answers with a JSON-RPC error — never with invented data.
//! The stdlib queries (`LIST_STDLIB`, `LIST_TRAITS`, `GET_SIGNATURE`,
//! `GET_EXAMPLE`) read the sources under `root` (default `stdlib`).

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
    (
        "LIST_STDLIB",
        "the module tree under `root` with item counts (`root` defaults to `stdlib`; point it at a package directory for that package's public API)",
    ),
    (
        "LIST_TRAITS",
        "every public trait under `root` with its method names",
    ),
    (
        "GET_SIGNATURE",
        "the header text of a public stdlib item (`path`: `Name`, `module::Name`, \
         `Type::method` or `module::Type::method`)",
    ),
    (
        "GET_EXAMPLE",
        "the example program of an item under `root` (its file in `examples/`); an error when it has none",
    ),
    (
        "EXPLAIN",
        "what a diagnostic code enforces and the move that satisfies it (`code`: \
         `E3002`, or `E3002/BORROW_ESCAPE`); `code` omitted lists every code",
    ),
];

/// The stdlib index of §13, read from `root` (default `stdlib`, relative to
/// the working directory).
fn stdlib_index(args: Option<&Json>) -> Result<lattice_tool::stdlib_index::Index, String> {
    let root = args
        .and_then(|a| get(a, "root"))
        .and_then(text_of)
        .unwrap_or("stdlib");
    lattice_tool::stdlib_index::build(std::path::Path::new(root))
}

fn stdlib_query(name: &str, args: Option<&Json>) -> Result<Json, String> {
    let idx = stdlib_index(args)?;
    match name {
        "LIST_STDLIB" => Ok(json_object(vec![(
            "modules",
            json_array(
                idx.modules
                    .iter()
                    .map(|m| {
                        json_object(vec![
                            ("layer", Json::Str(m.layer.clone())),
                            ("module", Json::Str(m.module.clone())),
                            ("items", Json::Int(m.items as i64)),
                        ])
                    })
                    .collect(),
            ),
        )])),
        "LIST_TRAITS" => Ok(json_array(
            idx.entries
                .iter()
                .filter(|e| e.kind == "trait")
                .map(|e| {
                    json_object(vec![
                        ("module", Json::Str(e.module.clone())),
                        ("name", Json::Str(e.name.clone())),
                        (
                            "methods",
                            json_array(e.methods.iter().map(|m| Json::Str(m.clone())).collect()),
                        ),
                    ])
                })
                .collect(),
        )),
        _ => unreachable!("stdlib_query is only called for its own tools"),
    }
}

fn item_path_arg(args: Option<&Json>) -> Result<String, String> {
    args.and_then(|a| get(a, "path"))
        .and_then(text_of)
        .map(str::to_string)
        .ok_or_else(|| "needs `path`".to_string())
}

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
    let stats = match &a.expansion {
        Some(expansion) => Stats::of_analysis(&a.core, expansion),
        None => Stats::of_program(&a.core),
    };
    Ok(stats.to_json())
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
        ("LIST_STDLIB", _) | ("LIST_TRAITS", _) => stdlib_query(name, args),
        ("GET_SIGNATURE", _) => {
            let path = item_path_arg(args)?;
            let idx = stdlib_index(args)?;
            let e = idx
                .find(&path)
                .ok_or_else(|| format!("no public stdlib item `{path}`"))?;
            let mut out = vec![
                ("path", Json::Str(e.path())),
                ("module", Json::Str(e.module.clone())),
                ("kind", Json::Str(e.kind.into())),
            ];
            if let Some(container) = &e.container {
                out.push(("container", Json::Str(container.clone())));
            }
            out.push(("signature", Json::Str(e.signature.clone())));
            Ok(json_object(out))
        }
        ("GET_EXAMPLE", _) => {
            let path = item_path_arg(args)?;
            let idx = stdlib_index(args)?;
            let e = idx
                .find(&path)
                .ok_or_else(|| format!("no public stdlib item `{path}`"))?;
            match &e.example {
                Some(code) => Ok(json_object(vec![
                    ("path", Json::Str(e.path())),
                    ("example", Json::Str(code.clone())),
                ])),
                None => Err(format!("no example file for `{path}`")),
            }
        }
        ("EXPLAIN", _) => explain_json(args),
        (other, _) => Err(format!("unknown tool `{other}`")),
    }
}

/// `EXPLAIN`: the published meaning of a code, or the whole table.
///
/// The knowledge is `lattice_tool::explain::TABLE` — the same table
/// `docs/tools/DIAGNOSTICS.md` is generated from — so an agent asking here and a
/// person reading the document cannot get different answers.
fn explain_json(args: Option<&Json>) -> Result<Json, String> {
    let asked = args
        .and_then(|a| get(a, "code"))
        .and_then(text_of)
        .unwrap_or_default();
    if asked.is_empty() {
        let rows: Vec<Json> = lattice_tool::explain::TABLE
            .iter()
            .map(|e| {
                json_object(vec![
                    ("code", Json::Str(e.code.code().into())),
                    ("name", Json::Str(e.code.name().into())),
                    ("means", Json::Str(e.means.into())),
                    ("fix", Json::Str(e.fix.into())),
                ])
            })
            .collect();
        return Ok(json_array(rows));
    }
    let asked_text: &str = asked;
    let (code_text, subcode) = match asked_text.split_once('/') {
        Some((code, sub)) => (code, Some(sub)),
        None => (asked_text, None),
    };
    let code = lattice_ast::diag::ErrorCode::ALL
        .iter()
        .copied()
        .find(|c| c.code() == code_text)
        .ok_or_else(|| {
            format!("`{code_text}` is not an §15.1 code (see `code` omitted for the list)")
        })?;
    let entry = lattice_tool::explain::entry(code);
    let mut out = vec![
        ("code", Json::Str(code.code().into())),
        ("name", Json::Str(code.name().into())),
        ("means", Json::Str(entry.means.into())),
        ("fix", Json::Str(entry.fix.into())),
    ];
    if let Some(sub) = subcode {
        out.push(("subcode", Json::Str(sub.into())));
        out.push((
            "checker_emits_subcode",
            Json::Bool(lattice_ast::subcodes::is_registered(sub)),
        ));
    }
    Ok(json_object(out))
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
                Err(msg) => id.clone().map(|i| rpc_error(i, -32602, &msg).compact()),
            }
        }
        // Lifecycle notifications and shutdown carry no result to send back.
        "notifications/initialized" | "exit" => None,
        "shutdown" => reply(Json::Null),
        other => {
            id.map(|i| rpc_error(i, -32601, &format!("method not found: `{other}`")).compact())
        }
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
            list.contains("LIST_STDLIB") && list.contains("GET_EXAMPLE"),
            "implemented stdlib queries not advertised: {list}"
        );
        assert!(
            list.contains("\"EXPLAIN\""),
            "the diagnostic-code query is not advertised: {list}"
        );
    }

    /// `EXPLAIN` answers from the same table `docs/tools/DIAGNOSTICS.md` is generated
    /// from, so an agent and a reader cannot be told different things.
    #[test]
    fn explain_answers_with_the_published_meaning() {
        let reply = call("EXPLAIN", r#""code":"E5001/RAW_ESCAPE""#);
        assert!(reply.contains("E5001"), "{reply}");
        assert!(
            reply.contains("checker_emits_subcode") && reply.contains(":true"),
            "{reply}"
        );
        // An unemitted but spec-named subcode is reported as such, not invented.
        let other = call("EXPLAIN", r#""code":"E3002/NOT_EMITTED_ANYWHERE""#);
        assert!(
            other.contains("checker_emits_subcode") && other.contains(":false"),
            "{other}"
        );
        let bad = call("EXPLAIN", r#""code":"E9999""#);
        assert!(
            bad.contains("error") && bad.contains("not an §15.1 code"),
            "{bad}"
        );
        let all = call("EXPLAIN", "");
        assert!(all.contains("E1001") && all.contains("E8006"), "{all}");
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

    fn stdlib_root() -> String {
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../stdlib")
            .to_string_lossy()
            .to_string()
    }

    /// One `tools/call` against the repository's stdlib; `extra` is either
    /// empty or a `"key":value` pair appended to the arguments.
    fn call(name: &str, extra: &str) -> String {
        let root = stdlib_root();
        let args = if extra.is_empty() {
            format!(r#""root":"{root}""#)
        } else {
            format!(r#""root":"{root}",{extra}"#)
        };
        handle(&format!(
            r#"{{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{{"name":"{name}","arguments":{{{args}}}}}}}"#
        ))
        .unwrap()
    }

    #[test]
    fn list_stdlib_reports_every_layer_module() {
        let r = call("LIST_STDLIB", "");
        assert!(r.contains(r#"\"module\":\"core/traits\""#), "{r}");
        assert!(r.contains(r#"\"module\":\"std/sort\""#), "{r}");
        assert!(r.contains(r#"\"layer\":\"core\""#), "{r}");
    }

    #[test]
    fn list_traits_names_the_fundamental_traits_with_methods() {
        let r = call("LIST_TRAITS", "");
        assert!(r.contains(r#"\"name\":\"Clone\""#), "{r}");
        assert!(r.contains(r#"\"methods\":[\"clone\"]"#), "{r}");
    }

    #[test]
    fn get_signature_returns_the_header_text_of_a_public_item() {
        let r = call("GET_SIGNATURE", r#""path":"Clone""#);
        assert!(r.contains(r#"\"signature\":\"pub trait Clone\""#), "{r}");
    }

    #[test]
    fn get_signature_unknown_item_is_an_error() {
        let r = call("GET_SIGNATURE", r#""path":"NoSuchThing""#);
        assert!(
            r.contains("-32602") && r.contains("no public stdlib item"),
            "{r}"
        );
    }

    #[test]
    fn get_example_without_an_example_attribute_is_an_error_not_data() {
        let r = call("GET_EXAMPLE", r#""path":"Clone""#);
        assert!(r.contains("-32602") && r.contains("no example file"), "{r}");
    }

    /// A throwaway stdlib tree: `files` are `(relative path, source)` pairs.
    fn temp_root(name: &str, files: &[(&str, &str)]) -> std::path::PathBuf {
        let root = std::env::temp_dir().join(format!("lat-mcp-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        for (rel, src) in files {
            let path = root.join(rel);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, src).unwrap();
        }
        root
    }

    fn call_at(root: &std::path::Path, name: &str, extra: &str) -> String {
        let args = if extra.is_empty() {
            format!(r#""root":"{}""#, root.display())
        } else {
            format!(r#""root":"{}",{extra}"#, root.display())
        };
        handle(&format!(
            r#"{{"jsonrpc":"2.0","id":9,"method":"tools/call","params":{{"name":"{name}","arguments":{{{args}}}}}}}"#
        ))
        .unwrap()
    }

    /// §13 covers every public item, including the ones that are not at file
    /// scope: a nested `mod` extends the module path, and an `impl` block's
    /// methods belong to the type that declares them.
    #[test]
    fn nested_modules_and_impl_methods_are_indexed() {
        let root = temp_root(
            "nested",
            &[(
                "core/tree.lat",
                r#"pub struct Point { x: u64 }

impl Point {
    fn norm(&self) -> u64 { self.x }
}

pub mod inner {
    pub fn depth() -> u64 { 3u64 }
}
"#,
            )],
        );
        let listing = call_at(&root, "LIST_STDLIB", "");
        assert!(listing.contains("core/tree/inner"), "{listing}");
        let method = call_at(&root, "GET_SIGNATURE", r#""path":"Point::norm""#);
        assert!(
            method.contains("method") && method.contains("fn norm(&self) -> u64"),
            "{method}"
        );
        let full = call_at(
            &root,
            "GET_SIGNATURE",
            r#""path":"core::tree::Point::norm""#,
        );
        assert!(full.contains("core::tree::Point::norm"), "{full}");
        let nested = call_at(
            &root,
            "GET_SIGNATURE",
            r#""path":"core::tree::inner::depth""#,
        );
        assert!(
            nested.contains("pub fn depth() -> u64"),
            "a nested module keeps its own items: {nested}"
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    /// A trait's methods are public elements of their own: an implementor has to
    /// provide them, so `GET_SIGNATURE` reaches them by both spellings, and a
    /// method never shadows the type it belongs to.
    #[test]
    fn trait_methods_are_reachable_without_parsing_the_trait_header() {
        let short = call("GET_SIGNATURE", r#""path":"Clone::clone""#);
        assert!(short.contains("fn clone(&self) -> Self"), "{short}");
        let full = call("GET_SIGNATURE", r#""path":"core::traits::Clone::clone""#);
        assert!(full.contains("core::traits::Clone::clone"), "{full}");
        let trait_itself = call("GET_SIGNATURE", r#""path":"core::traits::Clone""#);
        assert!(
            trait_itself.contains("pub trait Clone") && !trait_itself.contains(r#""container""#),
            "a type must not be shadowed by its own method: {trait_itself}"
        );
    }

    /// `GET_EXAMPLE` answers with a real program, and every example the index
    /// carries is one the checker accepts — an example that does not compile is
    /// worse than none.
    #[test]
    fn every_indexed_example_is_a_program_that_checks() {
        let index =
            lattice_tool::stdlib_index::build(std::path::Path::new(&stdlib_root())).unwrap();
        let examples: Vec<_> = index
            .entries
            .iter()
            .filter(|e| e.example.is_some())
            .collect();
        assert!(
            !examples.is_empty(),
            "no example files in stdlib: GET_EXAMPLE would answer nothing"
        );
        for entry in examples {
            let program = entry.example.clone().unwrap();
            let path = std::env::temp_dir().join(format!(
                "lat-mcp-example-{}-{}.lat",
                std::process::id(),
                entry.name
            ));
            std::fs::write(&path, &program).unwrap();
            let checked = call("CHECK", &format!(r#""path":"{}""#, path.display()));
            assert!(
                checked.contains(r#""[]""#),
                "example of `{}` does not check: {checked}",
                entry.path()
            );
            let _ = std::fs::remove_file(&path);
        }
    }

    #[test]
    fn get_example_returns_the_program_of_an_annotated_item() {
        let r = call("GET_EXAMPLE", r#""path":"core::numeric::is_even""#);
        assert!(
            r.contains("core::numeric::is_even")
                && r.contains("pub fn main(cap: &Cap[stdio]) -> i64"),
            "{r}"
        );
    }

    #[test]
    fn unimplemented_tool_is_an_error_not_data() {
        let r = handle(
            r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"NOT_A_QUERY","arguments":{}}}"#,
        )
        .unwrap();
        assert!(r.contains("-32602") && r.contains("unknown tool"), "{r}");
    }
}
