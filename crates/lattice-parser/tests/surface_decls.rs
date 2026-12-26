use lattice_ast::surface::ItemKind;
use lattice_parser::parse_program;

#[test]
fn field_and_variant_attributes_and_named_payloads_are_preserved() {
    let out = parse_program(
        0,
        r#"
pub struct S {
    #[ser(skip)]
    pub x: i64,
    #[dbg(redacted)]
    y: u64,
}

pub enum E {
    #[default]
    Empty,
    #[ser(rename = "pair")]
    Pair {
        #[ser(skip)]
        left: i64,
        right: own StringBuf[16],
    },
    Tuple(i64, bool),
}
"#,
    );
    assert!(
        out.diagnostics.is_empty(),
        "{:?}",
        out.diagnostics
            .iter()
            .map(|d| d.message.clone())
            .collect::<Vec<_>>()
    );

    let ItemKind::Struct(s) = &out.program.items[0].kind else {
        panic!("expected struct");
    };
    assert_eq!(s.fields.len(), 2);
    assert!(s.fields[0].attrs.iter().any(|a| a.name() == "ser"));
    assert!(s.fields[1].attrs.iter().any(|a| a.name() == "dbg"));

    let ItemKind::Enum(e) = &out.program.items[1].kind else {
        panic!("expected enum");
    };
    assert_eq!(e.variants.len(), 3);
    assert!(e.variants[0].attrs.iter().any(|a| a.name() == "default"));

    let pair = &e.variants[1];
    assert!(pair.named);
    assert!(pair.is_named());
    assert!(pair.attrs.iter().any(|a| a.name() == "ser"));
    assert!(pair.payload.is_empty());
    assert_eq!(pair.fields.len(), 2);
    assert_eq!(pair.payload_types().len(), 2);
    assert!(pair.fields[0].attrs.iter().any(|a| a.name() == "ser"));

    let tuple = &e.variants[2];
    assert!(!tuple.named);
    assert_eq!(tuple.payload.len(), 2);
    assert_eq!(tuple.payload_types().len(), 2);
}
