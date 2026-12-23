"""Untrusted proof text never becomes Lean source until Lean itself has parsed it as data."""

import json
from pathlib import Path
import re

FORBIDDEN = frozenset("""
set_option IO run_cmd run_meta run_elab run_tac logInfo logWarning logError dbg_trace
initialize builtin_initialize attribute elab macro macro_rules elab_rules syntax
declare_syntax_cat notation infix infixl infixr prefix postfix deriving namespace end
section open variable include omit universe import export theorem lemma def abbrev
structure class inductive opaque axiom example mutual private protected noncomputable
local scoped instance sorry sorryAx admit native_decide ofReduceBool trustCompiler
implemented_by extern unsafe partial lcProof cheat
""".split())
NAME = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")
RAW = re.compile(r'r(#*)"')
WORD = re.compile(r"[^\W\d][\w']*")


class Rejected(ValueError):
    pass


def tokens(text):
    """Fast lexical gate. Lean's own tokenizer and AST pass below are mandatory too."""
    i = 0
    while i < len(text):
        if text.startswith("--", i):
            line_end = text.find("\n", i)
            i = len(text) if line_end < 0 else line_end
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while depth:
                if i == len(text):
                    raise Rejected("unterminated comment")
                pair = text[i:i+2]
                depth += (pair == "/-") - (pair == "-/")
                i += 2 if pair in ("/-", "-/") else 1
        elif raw := RAW.match(text, i):
            end = '"' + raw[1]
            pos = text.find(end, raw.end())
            if pos < 0:
                raise Rejected("unterminated raw string")
            i = pos + len(end)
            yield "<literal>"
        elif text[i] in ('"', "'"):
            quote, i = text[i], i + 1
            while i < len(text) and text[i] != quote:
                i += 2 if text[i] == "\\" else 1
            if i >= len(text):
                raise Rejected("unterminated literal")
            i += 1
            yield "<literal>"
        elif text[i] == "«":
            pos = text.find("»", i)
            if pos <= i + 1 or "«" in text[i+1:pos]:
                raise Rejected("invalid quoted identifier")
            yield text[i+1:pos]
            i = pos + 1
        elif word := WORD.match(text, i):
            yield word[0]
            i = word.end()
        else:
            if not text[i].isspace():
                yield text[i]
            i += 1


def guard(body):
    if len(body.encode()) > 131072 or "\0" in body:
        raise Rejected("oversize or invalid proof")
    stream = tokens(body)
    if next(stream, None) != "by":
        raise Rejected("expected by tactic")
    for token in stream:
        if token.startswith("#") or token in FORBIDDEN or token == "»":
            raise Rejected(f"forbidden token {token}")


def parser_source(scope, header, body, closing):
    # runParserCategory checks EOF, including after the entire assembled declaration.
    # Recheck actual Lean tokens (including interpolated expressions and escaped names).
    def literal(value):
        return json.dumps(value, ensure_ascii=False)

    return f"""import Lean
import Shared
open Lean in
elab "checkProbeAST" : command => do
  let env ← getEnv
  let .ok proof := Parser.runParserCategory env `term {literal(body)}
    | throwError "invalid single term"
  unless proof.isOfKind ``Lean.Parser.Term.byTactic do
    throwError "expected a by proof"
  let .ok cmd := Parser.runParserCategory env `command {literal(header + body)}
    | throwError "invalid single declaration"
  unless cmd.isOfKind ``Lean.Parser.Command.declaration &&
      cmd[1].isOfKind ``Lean.Parser.Command.theorem do
    throwError "expected a theorem"
  let banned : List String := {literal(sorted(FORBIDDEN))}
  for node in proof.topDown do
    if node.isIdent then
      for part in node.getId.components do
        if banned.contains part.toString then throwError "forbidden identifier"
    if node.isAtom then
      let tok := node.getAtomVal
      if tok.startsWith "#" || banned.contains tok then throwError "forbidden token"
{scope}
checkProbeAST
{closing}
"""


def audit_source(target, prop=None, spec=None, prop_module="Shared"):
    # Consume exactly the repository kernel. No copy of the whitelist or ownership
    # algorithm in generated Lean. A changed script format must fail closed.
    script = (Path(__file__).resolve().parents[2] / "scripts/verify_axioms.sh").read_text()
    start = script.index('audit = r"""') + len('audit = r"""')
    kernel = script[start:script.index("\nrun_meta do", start)]
    if (prop is None) == (spec is None):
        raise ValueError("expected one frozen reference")
    for name in (target, prop or spec, prop_module):
        if not NAME.fullmatch(name):
            raise ValueError("invalid target name")
    imports = "import Lean\nimport Candidate\n" + ("import Spec\n" if spec else "")
    row = f"Candidate {target}" + (f" Spec {spec}" if spec else "")
    check = f"""
run_meta do
  let target ← auditOwned `Candidate `{target}
  unless target.name == `{target} && (target matches .thmInfo _) do
    throwError "candidate name or kind mismatch"
"""
    if prop:
        check += f"""
  let expected ← auditOwned `{prop_module} `{prop}
  unless expected.name == `{prop} && (expected matches .defnInfo _) &&
      expected.type.isProp && expected.levelParams == target.levelParams do
    throwError "invalid frozen Prop"
  let p := mkConst expected.name (target.levelParams.map mkLevelParam)
  unless ← withTransparency .all (isDefEq target.type p) do
    throwError "type mismatch"
"""
    else:
        check += f"""
  let expected ← auditOwned `Spec `{spec}
  unless expected.name == `{spec} && (expected matches .thmInfo _) &&
      expected.levelParams == target.levelParams do
    throwError "invalid frozen theorem or universe parameters"
"""
    return imports + kernel + check + f'  auditOne "{row}"\n'


def check_output(result, target):
    ax = r"(?:propext|Classical\.choice|Quot\.sound)"
    line = rf"OK Candidate {re.escape(target)} #\[(?:{ax}(?:, {ax})*)?\]\n"
    if result.returncode or result.stderr or not re.fullmatch(line, result.stdout):
        raise Rejected("audit failed: " + (result.stderr + result.stdout)[:1500])
    return result.stdout.rstrip()
