"""Shared helpers for the v4 Morse8 replay generators."""
from fractions import Fraction
from pathlib import Path

PREFIX = "FormalChemResearch.Morse8GlobalMin.Generated."
FULL = "FormalChemResearch.Morse8GlobalMin.Full."
UNIT = 10 ** 12
SCALE = 10 ** 12


def repo_root() -> Path:
    return Path(__file__).resolve().parents[4]


def evidence_dir() -> Path:
    return repo_root() / "studies/morse8-global-optimality/evidence/morse8_data"


def rat(value):
    q = Fraction(value)
    return f"({q.numerator}/{q.denominator})"


def module_source(imports, body):
    """Build a Lean 4.36 `module` file importing v4 modules."""
    lines = ["module", ""]
    for imp in imports:
        if not imp.startswith("FormalChemResearch."):
            imp = PREFIX + imp
        lines.append(f"public import {imp}")
    lines += ["", "@[expose] public section", "", body.rstrip() + "\n"]
    return "\n".join(lines)


def module_name(name):
    return PREFIX + name


def gen_file(out, name):
    path = Path(out) / "FormalChemResearch/Morse8GlobalMin/Generated" / f"{name}.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    return path


def convert_imports(imp: str) -> list[str]:
    """Map one legacy/v4 import to one or more v4 module names."""
    if imp.startswith("Conjectures.MorseAnd2DLJ.Morse8Lean."):
        return [FULL + imp.rsplit(".", 1)[1]]
    if imp == "Conjectures.MorseAnd2DLJ.GeneralSoundnessKernel":
        return [FULL + "KernelSoundness", FULL + "KernelSoundness2"]
    if imp == "Conjectures.MorseAnd2DLJ.GeneralRigidityUniqueness":
        return [FULL + "KernelRigidity", FULL + "KernelRigidity2"]
    if imp == "Conjectures.MorseAnd2DLJ.MorseSeparationAndTransition":
        return [FULL + "KernelMorse"]
    if imp.startswith("Conjectures."):
        raise ValueError(f"unknown legacy import {imp}")
    if imp.startswith("FormalChemResearch."):
        return [imp]
    return [PREFIX + imp]


def convert_import(imp: str) -> str:
    return convert_imports(imp)[0]


def finalize_lean(text: str) -> str:
    """Turn a legacy raw shard or a v4 module file into a canonical v4 module.

    Parses the leading `module` marker and import region even when the input is
    already a v4 module or contains blank lines between imports.  The returned
    text is asserted not to contain any residual `Conjectures.` reference.
    """
    lines = text.splitlines()
    i = 0
    n = len(lines)
    while i < n and lines[i].strip() == "":
        i += 1
    if i < n and lines[i].strip() == "module":
        i += 1
    imports: list[str] = []
    while i < n:
        s = lines[i].strip()
        if s.startswith("public import "):
            imp = s[len("public import "):].strip()
            imports.extend(convert_imports(imp))
            i += 1
        elif s.startswith("import "):
            imp = s[len("import "):].strip()
            imports.extend(convert_imports(imp))
            i += 1
        elif s == "" or s == "@[expose] public section":
            i += 1
        else:
            break
    rest = lines[i:]
    seen, ordered = set(), []
    for imp in imports:
        if imp not in seen:
            seen.add(imp)
            ordered.append(imp)
    header = ["module", ""]
    header += [f"public import {imp}" for imp in ordered]
    header += ["", "@[expose] public section", ""]
    result = "\n".join(header + rest) + "\n"
    if "Conjectures." in result:
        raise ValueError("residual Conjectures.* reference in finalized shard")
    return result
