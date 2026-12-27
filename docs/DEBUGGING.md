# Debug switches

The compiler has eight environment switches. They print to **stderr**, are off
unless set, and nothing in the repository machine-reads their output: they are
for a person reading a transcript, not part of the CLI, JSON or §16 surface. No
diagnostic, exit code or gate result depends on them.

Set the variable to any non-empty value; `LAT_DUMP_CORE=` (empty) counts as off.
The switches live in one place — `lattice_ast::debug::dump("…")` and
`lattice_ast::debug::trace_vm()` — so this table is the whole set.

| Variable | Prints | Where |
|---|---|---|
| `LAT_DUMP_PRE` | each function's regions as lowered, before region parameters are threaded | `lattice-expand` |
| `LAT_DUMP_CORE` | the same functions after threading and metadata finalisation — the core IR the backends consume | `lattice-expand` |
| `LAT_DUMP_DERIVE_SCHEMA` | the encoded §12.2 derive schema for each `derived` operation | `lattice-expand` |
| `LAT_DUMP_DERIVE_TYPES` | type-comparison decisions made while lowering a derive (for example borrow comparisons) | `lattice-expand` |
| `LAT_DUMP_DERIVE_VALUES` | derive values as the monomorphiser and the VM encode them | `lattice-expand`, `lattice-vm` |
| `LAT_DUMP_ERASE` | each erased region handed to a backend, with the parameter lists on both sides | `lattice-lir` |
| `LAT_DUMP_IR` | the emitted LLVM IR text before it is verified and written | `lattice-llvm` |
| `LAT_TRACE_VM` | each VM step with its bound parameters | `lattice-vm` |

A dump is a debugging aid, not evidence: §16 conformance is measured by
`lat conformance`, and these switches cannot change its verdict.

```bash
LAT_DUMP_CORE=1 lat check corpus/min/arr_len_axiom.lat 2> core.txt
LAT_TRACE_VM=1 lat run program.lat 2> trace.txt
```
