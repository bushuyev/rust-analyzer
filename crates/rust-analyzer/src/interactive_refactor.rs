//! The experimental command argument protocol used by Change Signature.

use anyhow::{Context, Result, ensure};
use ide::{FunctionSignature, SignatureParameter};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::{
    global_state::GlobalStateSnapshot,
    lsp::{ext, from_proto, to_proto},
};

pub(crate) const COMMAND: &str = "refactor.changeSignature";
const FIELD: &str = "signature";

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
struct Target {
    position: lsp_types::TextDocumentPositionParams,
    version: Option<i32>,
    baseline: Option<String>,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
struct Signature {
    name: String,
    parameters: Vec<Parameter>,
    return_type: Option<String>,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
struct Parameter {
    old_index: Option<usize>,
    name: String,
    #[serde(rename = "type")]
    ty: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    argument: Option<String>,
}

impl From<FunctionSignature> for Signature {
    fn from(signature: FunctionSignature) -> Self {
        Self {
            name: signature.name,
            return_type: signature.return_type,
            parameters: signature
                .parameters
                .into_iter()
                .map(|parameter| Parameter {
                    old_index: parameter.old_index,
                    name: parameter.name,
                    ty: parameter.ty,
                    argument: parameter.argument,
                })
                .collect(),
        }
    }
}

impl From<Signature> for FunctionSignature {
    fn from(signature: Signature) -> Self {
        Self {
            name: signature.name,
            return_type: signature.return_type,
            parameters: signature
                .parameters
                .into_iter()
                .map(|parameter| SignatureParameter {
                    old_index: parameter.old_index,
                    name: parameter.name,
                    ty: parameter.ty,
                    argument: parameter.argument,
                })
                .collect(),
        }
    }
}

#[derive(Debug, Default, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub(crate) struct InteractiveCommand {
    command: String,
    #[serde(default)]
    arguments: Vec<Value>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    form_answers: Vec<Answer>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    form_fields: Vec<Value>,
}

#[derive(Debug, Deserialize, Serialize)]
struct Answer {
    id: String,
    value: Value,
}

pub(crate) enum ResolveCommand {}
impl lsp_types::Request for ResolveCommand {
    const MESSAGE_DIRECTION: lsp_types::MessageDirection =
        lsp_types::MessageDirection::ClientToServer;
    type Params = InteractiveCommand;
    type Result = InteractiveCommand;
    const METHOD: lsp_types::LspRequestMethod<'_> =
        lsp_types::LspRequestMethod::new("command/resolve");
}

pub(crate) enum ExecuteCommand {}
impl lsp_types::Request for ExecuteCommand {
    const MESSAGE_DIRECTION: lsp_types::MessageDirection =
        lsp_types::MessageDirection::ClientToServer;
    type Params = InteractiveCommand;
    type Result = Value;
    const METHOD: lsp_types::LspRequestMethod<'_> =
        lsp_types::LspRequestMethod::new("workspace/executeCommand");
}

pub(crate) fn supported(config: &crate::config::Config) -> bool {
    let features = config.caps().experimental::<Value>("interactiveResolve");
    features.is_some_and(|features| {
        features["workspaceEditPreview"] == true
            && features["inputTypes"]
                .as_array()
                .is_some_and(|kinds| kinds.iter().any(|kind| kind == "string"))
    })
}

pub(crate) fn code_action(
    snap: &GlobalStateSnapshot,
    params: &lsp_types::CodeActionParams,
) -> Result<Option<ext::CodeAction>> {
    if !supported(&snap.config)
        || params.context.only.as_ref().is_some_and(|kinds| {
            !kinds.iter().any(|kind| {
                matches!(
                    kind.as_str(),
                    "" | "refactor" | "refactor.rewrite" | "refactor.rewrite.changeSignature"
                )
            })
        })
    {
        return Ok(None);
    }
    let position = lsp_types::TextDocumentPositionParams {
        text_document: params.text_document.clone(),
        position: params.range.start,
    };
    let Some(file) = from_proto::file_position(snap, &position)? else { return Ok(None) };
    if snap.analysis.prepare_change_signature(file)?.is_err() {
        return Ok(None);
    }
    let target = Target { position, version: snap.file_version(file.file_id), baseline: None };
    Ok(Some(ext::CodeAction {
        title: "Change Signature".into(),
        kind: Some(lsp_types::CodeActionKind::RefactorRewrite),
        command: Some(lsp_types::Command {
            title: "Change Signature".into(),
            command: COMMAND.into(),
            tooltip: None,
            arguments: Some(vec![serde_json::to_value(target)?]),
        }),
        ..ext::CodeAction::default()
    }))
}

fn read_target(
    snap: &GlobalStateSnapshot,
    command: &InteractiveCommand,
) -> Result<(Target, ide::FilePosition, String)> {
    ensure!(supported(&snap.config), "Client does not support safe Change Signature preview");
    ensure!(command.command == COMMAND, "Unsupported interactive command");
    let target: Target = serde_json::from_value(
        command.arguments.first().context("Missing signature target")?.clone(),
    )?;
    let position =
        from_proto::file_position(snap, &target.position)?.context("Target file disappeared")?;
    ensure!(
        target.version == snap.file_version(position.file_id),
        "The function source changed. Start again."
    );
    let current = snap.analysis.prepare_change_signature(position)??;
    let baseline = serde_json::to_string_pretty(&Signature::from(current))?;
    ensure!(
        target.baseline.as_ref().is_none_or(|old| old == &baseline),
        "The signature changed. Start again."
    );
    Ok((target, position, baseline))
}

fn answer(command: &InteractiveCommand, baseline: &str) -> Result<FunctionSignature> {
    let [field] = command.form_answers.as_slice() else {
        anyhow::bail!("Provide one signature answer")
    };
    ensure!(field.id == FIELD, "Unknown signature field");
    let requested: Signature =
        serde_json::from_str(field.value.as_str().context("Signature must be JSON text")?)?;
    let original: Signature = serde_json::from_str(baseline)?;
    ensure!(requested.name == original.name, "Use Rename Symbol to change the function name");
    Ok(requested.into())
}

pub(crate) fn resolve(
    snap: GlobalStateSnapshot,
    mut command: InteractiveCommand,
) -> Result<InteractiveCommand> {
    let (mut target, position, baseline) = read_target(&snap, &command)?;
    let validation = if command.form_answers.is_empty() {
        None
    } else {
        let result = match answer(&command, &baseline) {
            Ok(signature) => snap.analysis.change_signature(position, signature)?.map(|_| ()),
            Err(error) => Err(error),
        };
        match result {
            Ok(()) => {
                command.form_fields.clear();
                return Ok(command);
            }
            Err(error) => Some(format!("{error:#}")),
        }
    };
    target.baseline = Some(baseline.clone());
    command.arguments = vec![serde_json::to_value(target)?];
    let mut field = json!({
        "id": FIELD,
        "description": "Edit the ordered parameters. Keep each oldIndex, or use null and supply an argument for a new parameter.",
        "type": {"kind": "string"},
        "required": true,
        "default": baseline,
    });
    if let Some(error) = validation {
        field["error"] = json!(error);
    }
    command.form_fields = vec![field];
    Ok(command)
}

pub(crate) fn execute(snap: GlobalStateSnapshot, command: InteractiveCommand) -> Result<Value> {
    let (target, position, baseline) = read_target(&snap, &command)?;
    ensure!(
        target.baseline.is_some() && command.form_fields.is_empty(),
        "Resolve the command before execution"
    );
    let change = snap.analysis.change_signature(position, answer(&command, &baseline)?)??;
    let mut originals = serde_json::Map::new();
    for &file_id in change.source_file_edits.keys() {
        originals.insert(
            to_proto::url(&snap, file_id).to_string(),
            json!(&*snap.analysis.file_text(file_id)?),
        );
    }
    let edit = to_proto::workspace_edit(&snap, change)?;
    Ok(json!({
        "edit": edit,
        "originals": originals,
        "warnings": [
            "Only references in the active workspace and configuration are included. External or inactive callers may need changes.",
            "Review type, lifetime, and return changes and run cargo check after applying."
        ]
    }))
}
