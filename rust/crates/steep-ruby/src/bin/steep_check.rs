//! `steep check` of the project in the current directory: every source file
//! checked from its top level against the sidecars as they are on disk, and
//! the diagnostics its target reports at the default severity level
//! (`warning`), as `--save-expectations` records them.
//!
//! usage: steep_check <out.tsv> [patterns...]
//! The patterns narrow the sources as `steep check <patterns>` does. The
//! project's signatures are the ones of the gems its `ruby` finds, so a
//! project with a Gemfile runs this under `bundle exec`.
//!
//! out.tsv lines, one per diagnostic, in `Expectations#to_yaml` order:
//! `<path> <start line> <start character> <end line> <end character>
//! <SEVERITY> <code> <message>`, tab separated, lines 1-based, the message
//! with `\` and newlines escaped.
//!
//! With `PROJECT=<path>`, writes there what it read of the project, as
//! `scripts/steep_project.rb` writes what Steep reads, and checks nothing.
//! With `POSTCONDITION_ENTRIES=<path>`, also writes there what the
//! postconditions Runner reads of each file; with
//! `POSTCONDITIONS_SIDECAR=<path>` and `CONTRACTS_SIDECAR=<path>`, the
//! sidecars its Runner and `Contracts::Runner` write. With
//! `SPECIALIZATIONS_TRACE=<path>`, also runs `Specializations::Runner` and
//! appends there each check it makes and what each generation settles on,
//! as `scripts/steep_specializations_trace.rb` traces the Ruby one; with
//! `SPECIALIZATIONS_SIDECAR=<path>`, writes there the sidecar it leaves, and
//! with `DEFINED_METHODS_SIDECAR=<path>` the methods it found defined.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::time::Instant;

use steep_check::contracts_runner;
use steep_check::ignores::Located;
use steep_check::method_entry_inference;
use steep_check::postcondition_inference;
use steep_check::project::{Project, Target};
use steep_check::project_check::{Event, Program};
use steep_check::reported;
use steep_check::specializations_runner;
use steep_ruby::RubyFolder;
use steep_types::collections::HashSet;

/// A diagnostic as `Expectations::Diagnostic` holds it.
struct Reported {
    start: (u32, u32),
    end: (u32, u32),
    severity: String,
    code: String,
    message: String,
}

/// `LSPFormatter#format` of a diagnostic, kept where the target reports it
/// at the default severity level.
fn report(list: &mut Vec<Reported>, target: &Target, code: &[u8], diagnostic: Located<String>) {
    let name = diagnostic.class.trim_start_matches("Ruby::");
    let severity = match target.severities.get(name) {
        Some(Some(severity)) => severity.clone(),
        Some(None) => return,
        None => "error".to_string(),
    };
    if !matches!(severity.as_str(), "error" | "warning") {
        return;
    }
    let (start, end) = reported::lsp_range(code, diagnostic.range);
    list.push(Reported {
        start,
        end,
        severity: severity.to_uppercase(),
        code: diagnostic.class.to_string(),
        message: diagnostic.item,
    });
}

/// Writes the sidecar at `path`, or removes the one there.
fn write_sidecar(path: Option<String>, yaml: Option<String>) {
    let Some(path) = path else { return };
    match yaml {
        Some(yaml) => {
            if let Some(dir) = Path::new(&path).parent() {
                fs::create_dir_all(dir).expect("the sidecar's directory");
            }
            fs::write(&path, yaml).expect("the sidecar");
        }
        None => {
            let _ = fs::remove_file(&path);
        }
    }
}

fn write_postconditions(
    program: &Program<RubyFolder>,
    failures: &mut Vec<String>,
) -> Result<(), String> {
    let mut out = std::env::var("POSTCONDITION_ENTRIES")
        .ok()
        .map(|path| std::io::BufWriter::new(fs::File::create(path).expect("the entries out")));
    let sidecar = std::env::var("POSTCONDITIONS_SIDECAR").ok();
    if out.is_none() && sidecar.is_none() {
        return Ok(());
    }
    let inferred = program.postconditions(&mut |file| {
        let Some(out) = out.as_mut() else { return };
        writeln!(out, "S {}", file.path).expect("the entries out");
        let (before, after) = method_entry_inference::canon(file.flows);
        let entries = file
            .entries
            .iter()
            .map(|entry| postcondition_inference::canon(file.steep, entry));
        for line in before.into_iter().chain(entries).chain(after) {
            writeln!(out, "{line}").expect("the entries out");
        }
    })?;
    failures.extend(inferred.failures);
    write_sidecar(sidecar, inferred.output.dump());
    Ok(())
}

fn write_contracts(
    program: &Program<RubyFolder>,
    failures: &mut Vec<String>,
) -> Result<(), String> {
    let Ok(path) = std::env::var("CONTRACTS_SIDECAR") else {
        return Ok(());
    };
    let inferred = program.contracts()?;
    failures.extend(inferred.failures);
    write_sidecar(Some(path), contracts_runner::dump(&inferred.output));
    Ok(())
}

fn write_specializations(
    program: &Program<RubyFolder>,
    base: &str,
    failures: &mut Vec<String>,
) -> Result<(), String> {
    let trace = std::env::var("SPECIALIZATIONS_TRACE").ok();
    let sidecar = std::env::var("SPECIALIZATIONS_SIDECAR").ok();
    let defined_methods = std::env::var("DEFINED_METHODS_SIDECAR").ok();
    let string_evals = std::env::var("STRING_EVALS_SIDECAR").ok();
    if [&trace, &sidecar, &defined_methods, &string_evals]
        .iter()
        .all(|path| path.is_none())
    {
        return Ok(());
    }
    let inferred = program.specializations(&|| {
        let file = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(trace.as_ref()?)
            .expect("the specializations trace");
        Some(Box::new(std::io::BufWriter::new(file)))
    })?;
    let output = inferred.output;
    failures.extend(inferred.failures);
    write_sidecar(sidecar, specializations_runner::dump(&output));
    write_sidecar(
        defined_methods,
        specializations_runner::dump_defined_methods(&output),
    );
    write_sidecar(
        string_evals,
        specializations_runner::dump_string_evals(&output, base),
    );
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let Some((out, patterns)) = args.get(1..).and_then(<[String]>::split_first) else {
        eprintln!("usage: steep_check <out.tsv> [patterns...]");
        std::process::exit(2);
    };
    let project_dir = std::env::current_dir().expect("the project dir");
    let started = Instant::now();
    let project = Project::load(&project_dir, patterns).unwrap_or_else(|problem| {
        eprintln!("{problem}");
        std::process::exit(1);
    });
    if let Ok(path) = std::env::var("PROJECT") {
        fs::write(path, project.canon()).expect("the project out");
        return;
    }

    // SAFETY: the first and only Ruby started, from the main thread.
    let folder = RefCell::new(unsafe { RubyFolder::start() }.expect("embedded Ruby"));
    let program = Program::load(&project, &project_dir, &folder);

    let mut reports: BTreeMap<String, Vec<Reported>> = BTreeMap::new();
    let mut failures: Vec<String> = Vec::new();
    program.check(&mut |target, event| match event {
        Event::Problems(problems) => {
            let own: HashSet<&str> = target.own.iter().map(String::as_str).collect();
            for problem in problems {
                if !own.contains(&*problem.buffer) {
                    continue;
                }
                let path = Path::new(&*problem.buffer)
                    .strip_prefix(&project_dir)
                    .map_or_else(|_| problem.buffer.to_string(), |p| p.display().to_string());
                reports.entry(path).or_default().push(Reported {
                    start: (problem.location.start.0 - 1, problem.location.start.1),
                    end: (problem.location.end.0 - 1, problem.location.end.1),
                    severity: problem.severity.to_string(),
                    code: problem.code.to_string(),
                    message: problem.message,
                });
            }
        }
        Event::Unchecked(error) => {
            failures.push(format!("target {}: {error}", target.name));
        }
        Event::Unparsed {
            path,
            code,
            diagnostic,
        } => match diagnostic {
            Some(diagnostic) => {
                let list = reports.entry(path.to_string()).or_default();
                report(list, target, code, diagnostic);
            }
            None => failures.push(format!("{path}: unparsed")),
        },
        Event::Checked(visit) => {
            let path = visit.path;
            if let Some(error) = visit.error {
                failures.push(format!("{path}: {error}"));
                return;
            }
            let (located, unlocated) = reported::of_checked(visit.typing, visit.parsed, visit.code);
            for class in unlocated {
                failures.push(format!("{path}: {class} has no location"));
            }
            let list = reports.entry(path.to_string()).or_default();
            for diagnostic in located {
                report(list, target, visit.code, diagnostic);
            }
        }
    });
    let base = project_dir.to_string_lossy();
    let inferred = [
        write_contracts(&program, &mut failures),
        write_specializations(&program, &base, &mut failures),
        write_postconditions(&program, &mut failures),
    ];
    failures.extend(inferred.into_iter().filter_map(Result::err));
    let mut seen = HashSet::default();
    failures.retain(|failure| seen.insert(failure.clone()));
    failures.iter().for_each(|failure| eprintln!("{failure}"));

    let mut out = std::io::BufWriter::new(fs::File::create(out).expect("the output"));
    let mut total = 0;
    for (path, list) in &mut reports {
        list.sort_by(|a, b| {
            (a.start, a.end, &a.code, &a.severity, &a.message).cmp(&(
                b.start,
                b.end,
                &b.code,
                &b.severity,
                &b.message,
            ))
        });
        for d in list.iter() {
            let message = d.message.replace('\\', "\\\\").replace('\n', "\\n");
            writeln!(
                out,
                "{path}\t{}\t{}\t{}\t{}\t{}\t{}\t{message}",
                d.start.0 + 1,
                d.start.1,
                d.end.0 + 1,
                d.end.1,
                d.severity,
                d.code
            )
            .expect("write");
            total += 1;
        }
    }
    eprintln!(
        "diagnostics={total} failures={} total={:.2}s",
        failures.len(),
        started.elapsed().as_secs_f64()
    );
}
