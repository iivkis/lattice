use lattice_ast::span::SourceMap;
use lattice_parser::parse_program;

fn main() {
    let path = std::env::args().nth(1).expect("usage: dbg <file.lat>");
    let src = std::fs::read_to_string(&path).expect("read");
    let mut sm = SourceMap::new();
    sm.add(&path, src.clone());
    let out = parse_program(0, &src);
    for d in &out.diagnostics {
        let loc = sm.file(0).unwrap().loc(d.span.start);
        println!("{}:{}: {}: {}", loc.line, loc.col, d.label(), d.message);
    }
    println!(
        "items={} diagnostics={}",
        out.program.items.len(),
        out.diagnostics.len()
    );
}
