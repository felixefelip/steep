# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Overview

Steep is a gradual type checker for Ruby that reads type declarations from RBS (Ruby Signature) files and integrates with editors via Language Server Protocol.

In this fork the checker is written in Rust, in `rust/`, and loaded as a Ruby extension (`steep_ext`). The Ruby code in `lib/` is everything around it: the CLI, the Steepfile, the worker processes, the language server and the formatting of answers. The checker written in Ruby was removed (felixefelip/steep#929), so changes to it in `soutaro/steep` cannot be merged; they are ported by hand.

## Common Development Commands

### Running Tests
```bash
# Run all unit tests
rake test

# Run smoke tests (integration tests with expected diagnostics)
rake test:output

# Run a specific test file
ruby -Itest test/signature_service_test.rb

# Run current smoke test in a directory
cd smoke/alias && rake test:output:current
```

### Type Checking
```bash
# Type check the Steep codebase itself
bin/steep check

# Type check with specific severity
bin/steep check --severity=error

# Watch mode for continuous type checking
bin/steep watch

# Start language server
bin/steep langserver
```

### Building and Development
```bash
# Initial setup
bin/setup

# Build the Rust extension: once per Ruby version, and whenever rust/ changes
bundle exec rake compile

# Generate RBS signatures from test files using rbs-inline
rake rbs:generate

# Watch and regenerate RBS signatures
rake rbs:watch

# Install gem locally
bundle exec rake install

# Build gem
bundle exec rake build
```

## Architecture Overview

### Core Type Checking Flow
1. **Ruby side**: `Services::TypeCheckService` keeps the sources and signatures of each target; `Services::ExtensionChecker` hands them to the extension as a `SteepRust::Session`
2. **Extension**: parses the source (Prism), builds the RBS environment, types every expression and answers with plain data (diagnostics, types, definitions)
3. **Diagnostics**: `Diagnostic::ExtensionDiagnostic` carries each answer to the formatters; `Diagnostic::Ruby` keeps the severity templates a Steepfile configures

### Key Components

**The checker** (`rust/crates/`):
- `steep-types`, `steep-rbs`, `steep-syntax`: the type store, RBS (parser, environment, definitions), the parser gem's tree
- `steep-check`: typing (`construction.rs`), subtyping (`subtyping.rs`), and the contracts, postconditions and specializations inference
- `steep-ruby`: the core methods a literal folds through, run by Ruby itself, and the standalone `steep_check`
- `steep-ext`: the Ruby extension

**Language Server** (`lib/steep/server/`):
- `master.rb`: Coordinates worker processes
- `type_check_worker.rb`: Performs type checking in background
- `interaction_worker.rb`: Handles completion, hover, goto definition

**Services** (`lib/steep/services/`):
- `type_check_service.rb`: Manages incremental type checking
- `signature_service.rb`: Manages RBS signatures and dependencies
- `completion_provider.rb`: Provides code completion

### Testing Strategy

1. **Unit Tests**: `test/` for the Ruby code, `cargo test --workspace` in `rust/` for the Rust code
2. **Smoke Tests**: Integration tests in `smoke/` with:
   - Each test case in its own directory
   - `test_expectations.yml` defines expected diagnostics
   - Tests cover Ruby features and edge cases
3. **Checker cases**: `rust/cases/*.yml` (small projects and what is answered of them) and `rust/fixtures/*/expected/` (larger ones), compared by `rust/scripts/cases.rb` and `rust/scripts/expectations.rb`; `UPDATE_EXPECTATIONS=1` writes the answers instead

### Configuration

**Steepfile**: Defines type checking targets
- `check`: Directories to type check
- `signature`: RBS signature directories
- `library`: RBSs that rbs collection doesn't manage
- `collection_config`: Path to `rbs_collection.yaml` (the project root one is read by default)
- Multiple targets supported (app, test, bin)

**RBS Collection**: Manages external type definitions via `rbs_collection.steep.yaml`

## Key Implementation Details

- Self-hosted: Steep type-checks its own codebase
- Uses RBS 4.0.0.dev (development version)
- Requires Ruby 3.1.0+
- Diagnostic severity levels: error, warning, information, hint
- Supports gradual typing with @dynamic annotations
- Implements LSP for IDE integration

## Engineering principles (fork)

@docs/engineering/comments-only-when-code-is-hard.md
