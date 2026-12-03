# Rust pilot

Two vertical slices of the fork ported to Rust. Each one is checked against Ruby
on a workload recorded from `rbs_infer`'s `spec/dummy`, and timed on that same
workload. See felixefelip/steep#818 for the rewrite plan these pilots support.

| binary | ports | checked against | Ruby (3.4, YJIT) | Rust |
|---|---|---|---|---|
| `union_build` | `AST::Types::Union.build` / `Intersection.build` | 1.99M calls recorded from the specializations Runner | 3.17 s | 0.13 s |
| `ancestors` | RBS `DefinitionBuilder::AncestorBuilder` | 11,024 ancestor lists | 1.46 s | 0.013 s |
| `definitions` | RBS `DefinitionBuilder` (ancestors, `MethodBuilder`, instance/singleton/interface definitions) | CRC32 of all 10,978 definitions | 12.83 s (no validation) | 0.65 s |

The pilots use no crates. Ruby parses the RBS and dumps what the builders read, so
the Rust side starts from the same environment.

## Build

```bash
cd rust/pilot && cargo build --release
```

## Reproduce

Run the Ruby scripts from `rbs_infer/spec/dummy`, with that bundle (it loads this
checkout of Steep). The paths below are examples.

**Union / Intersection.build**

```bash
bundle exec ruby path/to/steep/rust/pilot/scripts/record_union_build.rb . /tmp/workload.tsv
bundle exec ruby --yjit path/to/steep/rust/pilot/scripts/replay_union_build.rb /tmp/workload.tsv 5
path/to/steep/rust/pilot/target/release/union_build /tmp/workload.tsv 5
```

**Ancestors**

```bash
bundle exec ruby path/to/steep/rust/pilot/scripts/dump_ancestors.rb . /tmp/env.tsv /tmp/oracle.tsv 5
path/to/steep/rust/pilot/target/release/ancestors /tmp/env.tsv /tmp/oracle.tsv 5
```

**Definitions**

```bash
bundle exec ruby path/to/steep/rust/pilot/scripts/dump_definitions.rb . /tmp/env2.tsv /tmp/oracle2.tsv
bundle exec ruby path/to/steep/rust/pilot/scripts/time_definition_builder.rb .
path/to/steep/rust/pilot/target/release/definitions /tmp/env2.tsv /tmp/oracle2.tsv 5 [ClassName]
```

`definitions` prints the number of definitions checked and mismatched. With a class
name as the last argument, it also prints that class's canonical rendering;
`DUMP_FULL=<file>` makes `dump_definitions.rb` write the same text for Ruby.

## Known gaps

- No validation: type application, variance, superclass and mixin checks.
- Inline Ruby declarations (`AST::Ruby::*`) are not read.
- `union_build` compares literals by their `Marshal` bytes, so two literals Ruby
  calls equal can differ (1 mismatch in the recorded workload).
