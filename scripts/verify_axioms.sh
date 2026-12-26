#!/usr/bin/env bash
set -euo pipefail
dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
if [[ ${CRNT_IN_QUEUE:-} != 1 ]]; then
  exec "$dir/build_queue.sh" "$dir/verify_axioms.sh" "$@"
fi
cd "$dir/.."
export PYTHONDONTWRITEBYTECODE=1
if ! command -v lake >/dev/null; then export PATH="$HOME/.elan/bin:$PATH"; fi

# Validate all identifiers before constructing imports. Send declarations as data,
# so the number of registered entries does not determine Lean's expression depth.
exec python3 -B - "$@" <<'PY'
import argparse
import json
from pathlib import Path
import re
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument("--profile", choices=["standard_only"], default="standard_only")
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--statement-module", metavar="SPEC")
mode.add_argument("--all-registered", action="store_true")
parser.add_argument("module", nargs="?")
parser.add_argument("declarations", nargs="*")
args = parser.parse_args()

def identifier(name):
    if not isinstance(name, str) or not re.fullmatch(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*", name):
        parser.error(f"invalid Lean name: {name!r}")
    return name

imports = set()
rows = []
def register(module, declarations):
    imports.add(identifier(module))
    if not isinstance(declarations, list) or not declarations:
        parser.error(f"no declarations for {module}")
    for item in declarations:
        decl, sep, expected = item.partition("=")
        if sep and not args.statement_module:
            parser.error("declaration mappings require --statement-module")
        row = [module, identifier(decl)]
        if args.statement_module:
            imports.add(identifier(args.statement_module))
            row.extend([args.statement_module, identifier(expected if sep else decl)])
        rows.append(" ".join(row))

if args.all_registered:
    if args.module or args.declarations:
        parser.error("--all-registered takes no positional arguments")
    import yaml
    catalog = yaml.safe_load(Path("registry/formalization.yaml").read_text())
    import sys
    sys.path.insert(0, "scripts")
    from verify import ROOT, build_and_audit
    targets = []
    for entry in catalog["entries"]:
        if entry["axioms"] != args.profile:
            parser.error(f"incorrect axiom profile: {entry['id']}")
        targets.append(identifier(entry["audit_module"]))
    if not targets:
        parser.error("empty audit registry")
    sources = list((ROOT / "lean").rglob("*.lean"))
    raise SystemExit(build_and_audit(["lake", "--wfail", "build", "FormalChemResearch", *targets], sources))
else:
    if not args.module:
        parser.error("expected MODULE DECL [DECL ...]")
    register(args.module, args.declarations)

audit = r"""
open Lean Meta
set_option maxHeartbeats 0

def auditOwned (modName requested : Name) : MetaM ConstantInfo := do
  let env ← getEnv
  let some targetModIdx := env.getModuleIdx? modName
    | throwError "missing module {modName}"
  let qualified := modName ++ requested
  let decl := if env.contains requested then requested else qualified
  let some info := env.find? decl | throwError "unknown declaration {requested} in {modName}"
  unless env.getModuleIdxFor? decl == some targetModIdx do
    throwError "ownership mismatch: {decl} is not defined in {modName}"
  if info.isUnsafe || info.isPartial then
    throwError "unsafe or partial declaration {decl}"
  if info matches .axiomInfo _ then
    throwError "axiom declaration {decl}"
  return info

def auditOne (row : String) : MetaM Unit := do
  let modName :: decl :: spec := (row.splitOn " ").map String.toName
    | throwError "invalid audit row"
  let target ← auditOwned modName decl
  let deps ← Lean.collectAxioms target.name
  unless deps.all (fun ax => #[`propext, `Classical.choice, `Quot.sound].contains ax) do
    throwError "nonstandard axioms for {target.name}: {deps}"
  if let [specMod, specDecl] := spec then
    let expected ← auditOwned specMod specDecl
    unless target.levelParams.length == expected.levelParams.length do
      throwError "universe arity mismatch for {target.name} and {expected.name}"
    let levels := target.levelParams.map mkLevelParam
    unless ← withTransparency .all (isDefEq target.type (expected.instantiateTypeLevelParams levels)) do
      throwError "type mismatch for {target.name} and {expected.name}"
  IO.println s!"OK {modName} {target.name} {deps}"

run_meta do
  for row in (AUDIT_ROWS : String).splitOn "\n" do
    auditOne row
"""
# Manual audits must not inspect a stale .olean after an edit.
built = subprocess.run(["lake", "--wfail", "-q", "build", *sorted(imports)])
if built.returncode:
    raise SystemExit(built.returncode)
source = "import Lean\n" + "".join(f"import {mod}\n" for mod in sorted(imports))
source += audit.replace("AUDIT_ROWS", json.dumps("\n".join(rows), ensure_ascii=False))
result = subprocess.run(["lake", "env", "lean", "--stdin"], input=source, text=True)
if result.returncode:
    raise SystemExit(result.returncode)
print(f"{len(rows)}/{len(rows)} declarations verified (standard_only)")
PY
