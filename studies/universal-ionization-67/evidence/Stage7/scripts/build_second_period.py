#!/usr/bin/env python3
"""Compile the SecondPeriod modules and audit each public theorem in its origin."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter

TRACK = Path(__file__).resolve().parents[1]
ROOT = TRACK.parents[3]
SOURCE = ROOT / "lean/Conjectures/UniversalIonization/Stage7/lean"
BUILD = TRACK / ".build"
NAMESPACE = "W4Ionization.SecondPeriod"
MODULES = (
    "Bernstein", "HomogeneousFamily", "SlaterTrials", "GeneralRiccati",
    "RiccatiDataBC", "RiccatiDataNO", "RiccatiDataFNe",
    "FluorineExteriorMatrix", "FluorineExteriorCert", "FluorineExteriorBridge",
    "SpectralFramework", "Main",
)


def lake_workspace():
    """Use the existing Mathlib cache in a linked worktree's common checkout."""
    marker = Path(".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean")
    git_link = ROOT / ".git"
    candidates = [ROOT]
    if git_link.is_file():
        gitdir = (ROOT / git_link.read_text().removeprefix("gitdir: ").strip()).resolve()
        common = gitdir / "commondir"
        if common.is_file():
            candidates.append((gitdir / common.read_text().strip()).resolve().parent)
    for candidate in candidates:
        if (candidate / marker).is_file():
            return candidate
    raise SystemExit("The repository's Lean 4.34.1 Mathlib cache is unavailable.")


def module_theorems(queue, workspace, env, modules):
    imports = "\n".join(f"import {module}" for module in modules)
    targets = ", ".join(f"`{module}" for module in modules)
    query = f"""{imports}
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for mod in #[{targets}] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {{mod}}"
    let data := env.header.moduleData[idx.toNat]!
    for decl in data.constants do
      if let .thmInfo _ := decl then
        unless decl.name.isInternalOrNum || isPrivateName decl.name do
          -- verify_axioms.sh accepts only ASCII identifiers.
          if decl.name.toString.toList.any (fun c => c.toNat > 127) then
            let axioms ← collectAxioms decl.name
            for ax in axioms do
              unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
                throwError "forbidden dependency {{ax}} in {{decl.name}}"
            IO.println s!"UNICODE_AUDIT {{decl.name}} {{axioms}}"
          IO.println s!"PUBLIC_THEOREM {{mod}} {{decl.name}}"
"""
    with TemporaryDirectory() as temp:
        probe = Path(temp) / "ListTheorems.lean"
        probe.write_text(query, encoding="utf-8")
        result = subprocess.check_output(
            [queue, "lake", "env", "lean", "-DwarningAsError=true", probe],
            cwd=workspace, env=env, text=True,
        )
    names = {module: [] for module in modules}
    for line in result.splitlines():
        if line.startswith("UNICODE_AUDIT "):
            print(line, flush=True)
        if line.startswith("PUBLIC_THEOREM "):
            _, module, name = line.split()
            names[module].append(name)
    return {module: sorted(decls) for module, decls in names.items()}


def compile_modules():
    """Run serially inside one build_queue slot with Lake's environment."""
    output = BUILD.joinpath(*NAMESPACE.split("."))
    output.mkdir(parents=True, exist_ok=True)
    for module in MODULES:
        src = SOURCE.joinpath(*NAMESPACE.split("."), f"{module}.lean")
        start = perf_counter()
        subprocess.run(["lean", "-DwarningAsError=true", f"--root={SOURCE}",
                        "-o", output / f"{module}.olean", src], check=True)
        print(f"COMPILE PASS {module} {perf_counter() - start:.2f}s", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true", help="Also audit every public theorem")
    args = parser.parse_args()

    workspace = lake_workspace()
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = (ROOT / "lean-toolchain").read_text().strip()
    env["PATH"] = f"{Path.home() / '.elan/bin'}{os.pathsep}{env['PATH']}"
    env.setdefault("CRNT_BUILD_SLOTS", "8")
    env.setdefault("CRNT_LEAN_THREADS", "2")
    env.setdefault("CRNT_LAKE_JOBS", "1")
    lean_path = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=workspace, env=env, text=True
    ).strip()
    env["LEAN_PATH"] = f"{lean_path}{os.pathsep}{BUILD}"

    queue = ROOT / "scripts/build_queue.sh"
    audit = ROOT / "scripts/verify_axioms.sh"

    for module in MODULES:
        src = SOURCE.joinpath(*NAMESPACE.split("."), f"{module}.lean")
        code = src.read_text()
        forbidden = re.search(r"\b(?:sorry|admit|axiom|native_decide|ofReduceBool)\b", code)
        if forbidden:
            raise SystemExit(f"{src}: forbidden token {forbidden[0]}")

    subprocess.run([queue, "lake", "env", sys.executable, "-B", "-c",
                    "from build_second_period import compile_modules; compile_modules()"],
                   cwd=workspace, env={**env, "PYTHONPATH": str(TRACK / "scripts")}, check=True)

    if args.audit:
        modules = [f"{NAMESPACE}.{name}" for name in MODULES]
        theorems = module_theorems(queue, workspace, env, modules)
        if not all(theorems.values()):
            raise RuntimeError("The Lean environment reported a module without public theorems")

        def audit_module(module):
            names = [name for name in theorems[module] if name.isascii()]
            if names:
                subprocess.run([audit, module, *names],
                               check=True, cwd=workspace, env=env)

        with ThreadPoolExecutor(max_workers=4) as pool:
            list(pool.map(audit_module, modules))
        print(f"AUDIT PASS {sum(map(len, theorems.values()))} public theorems", flush=True)
    print(f"BUILD PASS {len(MODULES)} modules, zero forbidden tokens", flush=True)


if __name__ == "__main__":
    main()
