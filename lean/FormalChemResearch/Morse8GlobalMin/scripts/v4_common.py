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


def convert_import(imp: str) -> str:
    if imp.startswith("Conjectures.MorseAnd2DLJ.Morse8Lean."):
        return FULL + imp.rsplit(".", 1)[1]
    if imp == "Conjectures.MorseAnd2DLJ.GeneralSoundnessKernel":
        return FULL + "KernelSoundness"
    if imp == "Conjectures.MorseAnd2DLJ.GeneralRigidityUniqueness":
        return FULL + "KernelRigidity"
    if imp == "Conjectures.MorseAnd2DLJ.MorseSeparationAndTransition":
        return FULL + "KernelMorse"
    if imp.startswith("Conjectures."):
        raise ValueError(f"unknown legacy import {imp}")
    if imp.startswith("FormalChemResearch."):
        return imp
    return PREFIX + imp


def finalize_lean(text: str) -> str:
    """Turn a legacy raw shard into a v4 `module` file.

    Already-v4 files (starting with `module`) are returned unchanged.
    """
    if text.lstrip().startswith("module"):
        return text
    lines = text.splitlines()
    imports, i = [], 0
    while i < len(lines):
        s = lines[i].strip()
        if s.startswith("import "):
            imports.append(convert_import(s[len("import "):].strip()))
            i += 1
        elif s == "" and not imports:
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
    return "\n".join(header + rest) + "\n"
