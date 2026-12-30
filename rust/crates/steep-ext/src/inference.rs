//! The sidecars a project's checks infer, for `Services::SidecarInference` to
//! write.

use std::cell::RefCell;
use std::path::Path;

use magnus::{function, prelude::*, Error, RModule, Ruby};
use steep_check::contracts::{Expr, Predicate};
use steep_check::project::{Project, Target};
use steep_check::project_check::Program;
use steep_check::{contracts_runner, evals_folds, specializations_runner};
use steep_ruby::RubyFolder;

use crate::error;

/// `[name, implicitly_returns_nil, underscore_casts, libraries, signatures,
/// sources]`: the signatures of the libraries and the target's own, absolute
/// and in the order the environment loads them, the sources relative to the
/// project.
type TargetRow = (String, bool, bool, Vec<String>, Vec<String>, Vec<String>);

/// `[base_dir, targets, registry sources, literal sources]`, as
/// `Session.read_project` takes the last two.
type ProjectRow = (String, Vec<TargetRow>, Vec<String>, Vec<String>);

type Pairs = Vec<(String, String)>;

/// `[sidecar, [[method, [[ivar, type]]]], failures]`, the sidecar nil where
/// there is nothing to write.
type Postconditions = (Option<String>, Vec<(String, Pairs)>, Vec<String>);

/// `[sidecar, [[method, [requirement]]], failures]`.
type Contracts = (Option<String>, Vec<(String, Vec<String>)>, Vec<String>);

/// `[[specializations, string evals and defined methods sidecars], [method and
/// its arguments], [eval call site], [[site, receiver type]], failures]`.
type Specializations = (
    Vec<Option<String>>,
    Vec<String>,
    Vec<String>,
    Pairs,
    Vec<String>,
);

fn with_program<T>(
    ruby: &Ruby,
    (base_dir, targets, registry_sources, literal_sources): ProjectRow,
    infer: impl FnOnce(&Program<RubyFolder>) -> Result<T, String>,
) -> Result<T, Error> {
    let base_dir = Path::new(&base_dir);
    let targets = targets
        .into_iter()
        .map(
            |(name, implicitly_returns_nil, underscore_casts, libraries, own, sources)| Target {
                name,
                implicitly_returns_nil,
                underscore_casts,
                project: own.iter().cloned().collect(),
                signatures: libraries.into_iter().chain(own).collect(),
                sources,
                ..Target::default()
            },
        )
        .collect();
    let project = Project {
        targets,
        registry_sources,
        literal_sources,
        folded: evals_folds::read(base_dir),
        erb_convention: std::env::var_os("STEEP_ERB_CONVENTION").is_some(),
        module_convention: std::env::var_os("STEEP_MODULE_CONVENTION").is_some(),
    };
    let folder = RefCell::new(RubyFolder::attached(ruby).map_err(|e| error(ruby, e))?);
    infer(&Program::load(&project, base_dir, &folder)).map_err(|e| error(ruby, e))
}

fn infer_postconditions(ruby: &Ruby, project: ProjectRow) -> Result<Postconditions, Error> {
    with_program(ruby, project, |program| {
        let inferred = program.postconditions(&mut |_| {})?;
        let methods = inferred
            .output
            .entries
            .iter()
            .map(|entry| {
                let ivars = entry.ivars.iter();
                let ivars = ivars.map(|(name, ty)| (name.clone(), ty.text.clone()));
                (entry.key(), ivars.collect())
            })
            .collect();
        Ok((inferred.output.dump(), methods, inferred.failures))
    })
}

fn infer_contracts(ruby: &Ruby, project: ProjectRow) -> Result<Contracts, Error> {
    with_program(ruby, project, |program| {
        let inferred = program.contracts()?;
        let methods = inferred
            .output
            .iter()
            .map(|(contract, _)| {
                let requires = contract.requires.iter().map(requirement).collect();
                (contract.key.clone(), requires)
            })
            .collect();
        Ok((
            contracts_runner::dump(&inferred.output),
            methods,
            inferred.failures,
        ))
    })
}

fn infer_specializations(ruby: &Ruby, project: ProjectRow) -> Result<Specializations, Error> {
    let base_dir = project.0.clone();
    with_program(ruby, project, |program| {
        let inferred = program.specializations(&|| None)?;
        let output = inferred.output;
        let tuples = output
            .methods
            .iter()
            .flat_map(|(key, entries)| {
                entries
                    .iter()
                    .map(move |(arguments, _)| format!("{key}{arguments}"))
            })
            .collect();
        let evals = output.evals.iter().map(|(site, _)| site.clone()).collect();
        Ok((
            vec![
                specializations_runner::dump(&output),
                specializations_runner::dump_string_evals(&output, &base_dir),
                specializations_runner::dump_defined_methods(&output),
            ],
            tuples,
            evals,
            output.unrecorded_receivers,
            inferred.failures,
        ))
    })
}

fn requirement(predicate: &Predicate) -> String {
    match predicate {
        Predicate::NotNil(expr) => format!("not_nil({})", written(expr)),
        Predicate::SelfType(ty) => format!("self_type({ty})"),
    }
}

fn written(expr: &Expr) -> String {
    match expr {
        Expr::SelfRef => "self".to_string(),
        Expr::Send {
            receiver,
            method,
            chain,
        } => {
            let mut path = vec![written(receiver), method.clone()];
            path.extend(chain.iter().cloned());
            path.join(".")
        }
    }
}

pub fn define(module: RModule) -> Result<(), Error> {
    module.define_singleton_method("infer_postconditions", function!(infer_postconditions, 1))?;
    module.define_singleton_method("infer_contracts", function!(infer_contracts, 1))?;
    module.define_singleton_method("infer_specializations", function!(infer_specializations, 1))
}
