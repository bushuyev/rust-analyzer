//! Semantic signature changes over the declarations and references in the active crate graph.

use std::collections::{BTreeMap, HashSet};

use anyhow::{Context, Result, bail, ensure};
use hir::{AsAssocItem, AssocItem, AssocItemContainer, Function, HasSource, Impl, Semantics};
use ide_db::text_edit::TextEdit;
use ide_db::{
    FilePosition, RootDatabase,
    defs::{Definition, NameClass, NameRefClass},
    search::{FileReferenceNode, ReferenceCategory},
    source_change::SourceChange,
};
use syntax::{
    AstNode, Edition, SourceFile, SyntaxKind, TextRange,
    algo::find_node_at_offset,
    ast::{self, HasArgList, HasName},
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignatureParameter {
    pub old_index: Option<usize>,
    pub name: String,
    pub ty: String,
    pub argument: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionSignature {
    pub name: String,
    pub parameters: Vec<SignatureParameter>,
    pub return_type: Option<String>,
}

pub(crate) fn prepare(db: &RootDatabase, position: FilePosition) -> Result<FunctionSignature> {
    let sema = Semantics::new(db);
    let functions = functions(&sema, position)?;
    signature(&source_fn(&sema, functions[0])?.1)
}

fn functions<'db>(
    sema: &Semantics<'db, RootDatabase>,
    position: FilePosition,
) -> Result<Vec<Function>> {
    let file = sema.parse_guess_edition(position.file_id);
    let function = find_node_at_offset::<ast::NameRef>(file.syntax(), position.offset)
        .and_then(|name| match NameRefClass::classify(sema, &name) {
            Some(NameRefClass::Definition(Definition::Function(function), _)) => Some(function),
            _ => None,
        })
        .or_else(|| {
            let function = find_node_at_offset::<ast::Fn>(file.syntax(), position.offset)?;
            // In a body, require a function reference explicitly.
            if function
                .body()
                .is_some_and(|body| body.syntax().text_range().contains(position.offset))
            {
                return None;
            }
            sema.to_def(&function)
        })
        .context("Place the cursor on a function declaration or a direct reference")?;
    let trait_def = match function.as_assoc_item(sema.db).map(|it| it.container(sema.db)) {
        Some(AssocItemContainer::Trait(trait_def)) => Some(trait_def),
        Some(AssocItemContainer::Impl(implementation)) => implementation.trait_(sema.db),
        None => None,
    };
    let Some(trait_def) = trait_def else { return Ok(vec![function]) };
    let name = function.name(sema.db);
    let declaration =
        trait_def.function(sema.db, name.clone()).context("Trait declaration is unavailable")?;
    let mut functions = vec![declaration];
    for implementation in Impl::all_for_trait(sema.db, trait_def) {
        functions.extend(implementation.items(sema.db).into_iter().filter_map(|item| match item {
            AssocItem::Function(function) if function.name(sema.db) == name => Some(function),
            _ => None,
        }));
    }
    ensure!(functions.contains(&function), "The selected trait implementation is unavailable");
    Ok(functions)
}

fn source_fn(
    sema: &Semantics<'_, RootDatabase>,
    function: Function,
) -> Result<(ide_db::FileId, ast::Fn)> {
    let source = function.source(sema.db).context("Function source is unavailable")?;
    let file = source.file_id.file_id().context("Macro-generated functions are unsupported")?;
    let file_id = file.file_id(sema.db);
    ensure!(
        !crate::references::is_library_file(sema.db, file_id),
        "A related declaration is in a dependency"
    );
    ensure!(
        source.value.abi().is_none() && !function.is_unsafe(sema.db),
        "Extern or unsafe signatures are unsupported"
    );
    Ok((file_id, source.value))
}

fn binding(param: &ast::Param) -> Result<ast::IdentPat> {
    let Some(ast::Pat::IdentPat(binding)) = param.pat() else {
        bail!("Only ordinary named parameters are supported");
    };
    ensure!(
        binding.ref_token().is_none() && binding.pat().is_none(),
        "Pattern parameters are unsupported"
    );
    Ok(binding)
}

fn signature(function: &ast::Fn) -> Result<FunctionSignature> {
    let list = function.param_list().context("Function has no parameter list")?;
    let parameters = list
        .params()
        .enumerate()
        .map(|(index, parameter)| {
            let name = binding(&parameter)?.name().context("Unnamed parameter")?.text().to_string();
            let ty = parameter.ty().context("Missing parameter type")?.syntax().text().to_string();
            Ok(SignatureParameter { old_index: Some(index), name, ty, argument: None })
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(FunctionSignature {
        name: function.name().context("Unnamed function")?.text().to_string(),
        parameters,
        return_type: function
            .ret_type()
            .and_then(|ret| ret.ty())
            .map(|ty| ty.syntax().text().to_string()),
    })
}

pub(crate) fn change(
    db: &RootDatabase,
    position: FilePosition,
    replacement: FunctionSignature,
) -> Result<SourceChange> {
    let sema = Semantics::new(db);
    let functions = functions(&sema, position)?;
    let original = signature(&source_fn(&sema, functions[0])?.1)?;
    let count = original.parameters.len();
    let order = replacement
        .parameters
        .iter()
        .filter_map(|parameter| parameter.old_index)
        .collect::<Vec<_>>();
    let mut indexes = HashSet::new();
    for index in order.iter().copied() {
        ensure!(
            index < count && indexes.insert(index),
            "Unknown or repeated parameter identity {index}"
        );
    }
    let mut names = HashSet::new();
    for parameter in &replacement.parameters {
        ensure!(names.insert(&parameter.name), "Parameter names must be unique");
        ensure!(
            !parameter.name.is_empty() && !parameter.ty.trim().is_empty(),
            "A parameter needs a name and a type"
        );
        if parameter.old_index.is_none() {
            let argument = parameter
                .argument
                .as_deref()
                .filter(|s| !s.trim().is_empty())
                .context("Provide an argument expression for every new parameter")?;
            ensure!(
                ast::Expr::parse(argument, Edition::LATEST).errors().is_empty(),
                "Invalid argument expression"
            );
        }
    }
    let syntax_check = format!(
        "fn signature({}){} {{}}",
        replacement
            .parameters
            .iter()
            .map(|param| format!("{}: {}", param.name, param.ty))
            .collect::<Vec<_>>()
            .join(", "),
        replacement.return_type.as_ref().map_or_else(String::new, |ty| format!(" -> {ty}")),
    );
    let parsed = SourceFile::parse(&syntax_check, Edition::LATEST);
    ensure!(parsed.errors().is_empty(), "Invalid Rust parameter or return type syntax");
    let parsed_fn =
        parsed.tree().syntax().children().find_map(ast::Fn::cast).context("Invalid signature")?;
    let parsed_signature = signature(&parsed_fn)?;
    ensure!(
        parsed.tree().syntax().children().count() == 1
            && parsed_signature.parameters.len() == replacement.parameters.len()
            && parsed_signature.parameters.iter().zip(&replacement.parameters).all(
                |(parsed, requested)| {
                    parsed.name == requested.name && parsed.ty == requested.ty.trim()
                }
            )
            && parsed_signature.return_type.as_deref()
                == replacement.return_type.as_deref().map(str::trim),
        "Each field must contain exactly one name or type"
    );

    let mut edits: BTreeMap<ide_db::FileId, Vec<(TextRange, String)>> = BTreeMap::new();
    let structural =
        replacement.parameters.iter().map(|param| param.old_index).ne((0..count).map(Some));
    let reordered = order.windows(2).any(|pair| pair[0] > pair[1]);
    let check_calls = structural
        || replacement.return_type != original.return_type
        || replacement.parameters.iter().any(|parameter| {
            parameter.old_index.is_some_and(|index| original.parameters[index].ty != parameter.ty)
        });
    let mut seen_calls = HashSet::new();
    for &function in &functions {
        let (file_id, declaration) = source_fn(&sema, function)?;
        let list = declaration.param_list().context("Missing parameter list")?;
        let current = signature(&declaration)?;
        ensure!(
            current.parameters.len() == count,
            "A related declaration has a different parameter count"
        );
        ensure!(!has_comments(list.syntax()), "Comments inside a parameter list would be lost");
        for (index, param) in list.params().enumerate() {
            let binding = binding(&param)?;
            let old = &original.parameters[index];
            let current = &current.parameters[index];
            let new = replacement.parameters.iter().find(|param| param.old_index == Some(index));
            let rename = new.filter(|param| param.name != old.name && param.name != current.name);
            if new.is_some() && rename.is_none() {
                continue;
            }
            if declaration.body().is_none() {
                continue;
            }
            let local = sema.to_def(&binding).context("Could not resolve a parameter binding")?;
            let usages = Definition::Local(local).usages(&sema).all();
            if let Some(rename) = rename {
                let body = declaration.body().context("Missing function body")?;
                ensure!(
                    !body
                        .syntax()
                        .descendants_with_tokens()
                        .filter_map(|element| element.into_token())
                        .any(|token| token.text() == rename.name
                            || token.text().strip_prefix("r#") == Some(&rename.name)),
                    "Renaming a parameter to {} would risk capturing an existing name",
                    rename.name
                );
                for (used_file, references) in usages {
                    ensure!(
                        used_file.file_id(db) == file_id,
                        "Parameter use is outside its source file"
                    );
                    for reference in references {
                        let Some(name) = reference.name.as_name_ref() else {
                            bail!("Unsupported parameter use")
                        };
                        ensure!(
                            !sema.hir_file_for(name.syntax()).is_macro(),
                            "Cannot rename a parameter inside a macro"
                        );
                        match NameRefClass::classify(&sema, &name) {
                            Some(NameRefClass::Definition(Definition::Local(found), _))
                                if found == local =>
                            {
                                ()
                            }
                            _ => bail!("Cannot rename a shorthand or ambiguous parameter use"),
                        }
                        edits
                            .entry(file_id)
                            .or_default()
                            .push((reference.range, rename.name.clone()));
                    }
                }
            } else {
                ensure!(
                    usages.is_empty(),
                    "Cannot remove parameter {} because the body uses it",
                    current.name
                );
            }
        }
        let mut parameters = list
            .self_param()
            .map(|receiver| receiver.syntax().text().to_string())
            .into_iter()
            .collect::<Vec<_>>();
        let mut actual_names = HashSet::new();
        for proposed in &replacement.parameters {
            let (name, ty, mutable) = if let Some(index) = proposed.old_index {
                let old = &original.parameters[index];
                let current = &current.parameters[index];
                let param = list.params().nth(index).context("Missing related parameter")?;
                (
                    if proposed.name == old.name { &current.name } else { &proposed.name },
                    if proposed.ty == old.ty { &current.ty } else { &proposed.ty },
                    binding(&param)?.mut_token().is_some(),
                )
            } else {
                (&proposed.name, &proposed.ty, false)
            };
            ensure!(
                actual_names.insert(name),
                "Parameter names would conflict in a related implementation"
            );
            if proposed.old_index.is_none()
                && let Some(body) = declaration.body()
            {
                ensure!(
                    !body
                        .syntax()
                        .descendants_with_tokens()
                        .filter_map(|element| element.into_token())
                        .any(|token| token.text() == name
                            || token.text().strip_prefix("r#") == Some(name)),
                    "Adding parameter {name} would risk capturing an existing name"
                );
            }
            parameters.push(format!("{}{name}: {ty}", if mutable { "mut " } else { "" }));
        }
        let list_range = list.syntax().text_range();
        edits
            .entry(file_id)
            .or_default()
            .push((list_range, format!("({})", parameters.join(", "))));
        if replacement.return_type != original.return_type {
            let (range, return_type) = match (declaration.ret_type(), &replacement.return_type) {
                (Some(existing), Some(ty)) => {
                    let range = existing.ty().context("Missing return type")?.syntax().text_range();
                    (range, ty.clone())
                }
                (None, Some(ty)) => (TextRange::empty(list_range.end()), format!(" -> {ty}")),
                (Some(existing), None) => (existing.syntax().text_range(), String::new()),
                (None, None) => (TextRange::empty(list_range.end()), String::new()),
            };
            edits.entry(file_id).or_default().push((range, return_type));
        }

        if !check_calls {
            continue;
        }
        for (file, references) in
            Definition::Function(function).usages(&sema).include_self_refs().all()
        {
            let file_id = file.file_id(db);
            ensure!(
                !crate::references::is_library_file(db, file_id),
                "A reference is in a dependency"
            );
            for reference in references {
                if reference.category.contains(ReferenceCategory::IMPORT) {
                    continue;
                }
                let name = match reference.name {
                    FileReferenceNode::NameRef(name) => name,
                    FileReferenceNode::Name(name)
                        if matches!(
                            NameClass::classify(&sema, &name),
                            Some(NameClass::Definition(Definition::Function(related)))
                                if functions.contains(&related)
                        ) =>
                    {
                        continue;
                    }
                    _ => bail!("Unsupported function reference"),
                };
                let in_macro = sema.hir_file_for(name.syntax()).is_macro();
                let parent = name.syntax().parent().context("Unsupported function reference")?;
                let (arguments, receiver) = if let Some(method) =
                    ast::MethodCallExpr::cast(parent.clone())
                {
                    (method.arg_list(), false)
                } else {
                    let segment = ast::PathSegment::cast(parent)
                        .context("A non-call reference prevents changing the parameter list")?;
                    let path = segment.parent_path();
                    let call = path.syntax().parent().and_then(|expr| ast::CallExpr::cast(expr.parent()?))
                        .context("A function value or indirect call prevents changing the parameter list")?;
                    ensure!(
                        call.expr().is_some_and(|expr| expr
                            .syntax()
                            .text_range()
                            .contains_range(path.syntax().text_range())),
                        "A non-call reference prevents changing the parameter list"
                    );
                    (call.arg_list(), list.self_param().is_some())
                };
                let mut arguments = arguments.context("Missing call argument list")?;
                let range = if in_macro {
                    let mapped_name = sema
                        .original_range_opt(name.syntax())
                        .context("The callee is generated by a macro")?;
                    let mapped = sema
                        .original_range_opt(arguments.syntax())
                        .context("The argument list is generated by a macro")?;
                    ensure!(
                        mapped_name.file_id.file_id(db) == file_id
                            && mapped_name.range == reference.range
                            && mapped.file_id.file_id(db) == file_id,
                        "Cannot map a macro-generated call to its source file"
                    );
                    let original = format!("signature{}", mapped.text(db));
                    let parsed = ast::Expr::parse(&original, Edition::LATEST);
                    ensure!(parsed.errors().is_empty(), "Cannot parse the source argument list");
                    let ast::Expr::CallExpr(call) = parsed.tree() else {
                        bail!("Cannot parse the source argument list");
                    };
                    let source_arguments =
                        call.arg_list().context("Cannot locate the source argument list")?;
                    let tokens = |node: &syntax::SyntaxNode| {
                        node.descendants_with_tokens()
                            .filter_map(|element| element.into_token())
                            .filter(|token| token.kind() != SyntaxKind::WHITESPACE)
                            .map(|token| token.text().to_owned())
                            .collect::<Vec<_>>()
                    };
                    ensure!(
                        tokens(source_arguments.syntax()) == tokens(arguments.syntax()),
                        "Cannot map a macro-generated call to its exact source"
                    );
                    arguments = source_arguments;
                    mapped.range
                } else {
                    arguments.syntax().text_range()
                };
                if !structural || !seen_calls.insert((file_id, range)) {
                    continue;
                }
                ensure!(
                    !has_comments(arguments.syntax()),
                    "Comments inside a call argument list would be lost"
                );
                let mut args = arguments.args();
                let mut rewritten = Vec::new();
                if receiver {
                    rewritten.push(
                        args.next()
                            .context("Missing explicit method receiver")?
                            .syntax()
                            .text()
                            .to_string(),
                    );
                }
                let args = args.collect::<Vec<_>>();
                ensure!(args.len() == count, "A call has an unexpected number of arguments");
                for (index, argument) in args.iter().enumerate() {
                    if reordered || !indexes.contains(&index) {
                        ensure!(
                            inert(argument),
                            "Reordering or removing this argument could change evaluation or ownership"
                        );
                    }
                }
                for param in &replacement.parameters {
                    rewritten.push(match param.old_index {
                        Some(index) => args[index].syntax().text().to_string(),
                        None => param.argument.clone().context("A new argument is required")?,
                    });
                }
                edits
                    .entry(file_id)
                    .or_default()
                    .push((range, format!("({})", rewritten.join(", "))));
            }
        }
    }

    let mut change = SourceChange::default();
    for (file, mut edits) in edits {
        edits.sort_by_key(|(range, _)| (range.start(), range.end()));
        ensure!(
            !edits.windows(2).any(|pair| pair[0].0.end() > pair[1].0.start()),
            "Nested calls require overlapping edits"
        );
        let mut builder = TextEdit::builder();
        for (range, replacement) in edits {
            builder.replace(range, replacement);
        }
        change.insert_source_edit(file, builder.finish());
    }
    Ok(change)
}

fn has_comments(node: &syntax::SyntaxNode) -> bool {
    node.descendants_with_tokens()
        .filter_map(|element| element.into_token())
        .any(|token| token.kind() == SyntaxKind::COMMENT)
}

fn inert(expr: &ast::Expr) -> bool {
    matches!(expr, ast::Expr::Literal(literal) if matches!(
        literal.kind(),
        ast::LiteralKind::IntNumber(_) | ast::LiteralKind::FloatNumber(_)
            | ast::LiteralKind::Bool(_) | ast::LiteralKind::Char(_) | ast::LiteralKind::String(_)
    ))
}

#[cfg(test)]
mod tests {
    use crate::fixture;

    #[test]
    fn reorder_add_rename_and_remove() {
        let (analysis, position) = fixture::position(
            r#"
fn $0calculate(x: i32, unused: i32, y: i32) -> i32 { x - y }
fn main() { let result = calculate(10, 0, 3); }
"#,
        );
        let mut signature =
            analysis.prepare_change_signature(position).expect("analysis").expect("signature");
        signature.parameters.remove(1);
        signature.parameters.reverse();
        signature.parameters[1].name = "left".into();
        signature.parameters.push(super::SignatureParameter {
            old_index: None,
            name: "_flag".into(),
            ty: "bool".into(),
            argument: Some("false".into()),
        });
        let change =
            analysis.change_signature(position, signature).expect("analysis").expect("rewrite");
        let mut actual = analysis.file_text(position.file_id).expect("file text").to_string();
        change.source_file_edits[&position.file_id].0.iter().rev().for_each(|edit| {
            actual.replace_range(std::ops::Range::<usize>::from(edit.delete), &edit.insert)
        });
        assert!(
            actual.contains("fn calculate(y: i32, left: i32, _flag: bool) -> i32 { left - y }"),
            "{actual}"
        );
        assert!(actual.contains("calculate(3, 10, false)"), "{actual}");
    }

    #[test]
    fn cross_crate_generic_function() {
        let (analysis, position) = fixture::position(
            r#"
//- /lib.rs new_source_root:local crate:lib
pub fn $0first<T>(value: T, _flag: bool) -> T { value }
//- /main.rs new_source_root:local crate:app deps:lib
fn main() { let value = lib::first(7, false); }
"#,
        );
        let mut signature =
            analysis.prepare_change_signature(position).expect("analysis").expect("signature");
        signature.parameters.pop();
        let change =
            analysis.change_signature(position, signature).expect("analysis").expect("rewrite");
        assert_eq!(change.source_file_edits.len(), 2);
        assert!(
            change
                .source_file_edits
                .values()
                .any(|(edit, _)| { edit.iter().any(|edit| edit.insert == "(7)") })
        );
    }

    #[test]
    fn reject_macro_generated_call() {
        let (analysis, position) = fixture::position(
            r#"
fn $0calculate(x: i32, y: i32) -> i32 { x - y }
macro_rules! invoke { ($callee:ident) => { $callee(10, 3) } }
fn main() { let _ = invoke!(calculate); }
"#,
        );
        let mut signature =
            analysis.prepare_change_signature(position).expect("analysis").expect("signature");
        signature.parameters.reverse();
        let error = analysis
            .change_signature(position, signature)
            .expect("analysis")
            .expect_err("macro-generated arguments cannot be rewritten");
        assert!(error.to_string().contains("macro"), "{error}");
    }

    #[test]
    fn reject_value_and_used_parameter() {
        let (analysis, position) = fixture::position(
            r#"
fn $0calculate(x: i32, y: i32) -> i32 { x - y }
fn other() { let indirect = calculate; }
"#,
        );
        let mut signature =
            analysis.prepare_change_signature(position).expect("analysis").expect("signature");
        signature.parameters.reverse();
        let error = analysis
            .change_signature(position, signature.clone())
            .expect("analysis")
            .expect_err("function value");
        assert!(error.to_string().contains("function value"));
        signature.parameters.pop();
        let error = analysis
            .change_signature(position, signature)
            .expect("analysis")
            .expect_err("parameter used in body");
        assert!(error.to_string().contains("body uses"));
    }
}
