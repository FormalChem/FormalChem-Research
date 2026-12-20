"""Rebuild the continuous Coulomb atom and audit its Lean declarations."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from build_obstructions import lake_root


TRACK = Path(__file__).resolve().parents[1]
ROOT = TRACK.parents[3]
SOURCE = ROOT / "lean/Conjectures/UniversalIonization/Stage7/lean"
OUTPUT = TRACK / ".build"
PREFIX = "W4Ionization.RealHamiltonian"
FORBIDDEN = re.compile(r"\b(sorry|admit|axiom|native_decide|ofReduceBool)\b")
QUEUE = ROOT / "scripts/build_queue.sh"


def sources_and_dependencies():
    paths = {}
    dependencies = {}
    for path in sorted((SOURCE / "W4Ionization/RealHamiltonian").rglob("*.lean")):
        module = ".".join(path.relative_to(SOURCE).with_suffix("").parts)
        source = path.read_text()
        if match := FORBIDDEN.search(source):
            raise ValueError(f"{path} contains {match.group()}")
        paths[module] = path
        deps = re.findall(r"^import (\S+)", source, re.MULTILINE)
        for dep in deps:
            if not dep.startswith((PREFIX + ".", "Mathlib.")) and dep != "Mathlib":
                raise ValueError(f"unexpected import {dep} in {module}")
        dependencies[module] = [dep for dep in deps if dep.startswith(PREFIX + ".")]
    missing = {dep for deps in dependencies.values() for dep in deps if dep not in paths}
    if missing:
        raise ValueError(f"missing vendored sources: {sorted(missing)}")
    TopologicalSorter(dependencies).prepare()
    return paths, dependencies


def compile_batch(modules):
    # The parent starts this process inside a budgeted Lake environment.
    for module in modules:
        relative = Path(*module.split("."))
        source = (SOURCE / relative).with_suffix(".lean")
        dest = (OUTPUT / relative).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        start = monotonic()
        subprocess.run(["lean", "-DwarningAsError=true", f"--root={SOURCE}",
                        "-o", dest, source], check=True)
        print(f"{module} compiled in {monotonic() - start:.2f}s", flush=True)


def olean_of(module):
    return (OUTPUT / Path(*module.split("."))).with_suffix(".olean")


def up_to_date(paths, dependencies):
    """Modules whose .olean is strictly newer than their source and transitive imports.

    Walk in topological order so a rebuilt import invalidates every dependent.
    """
    fresh = set()
    for module in TopologicalSorter(dependencies).static_order():
        olean = olean_of(module)
        source = paths[module]
        if not olean.is_file() or not olean.stat().st_size or olean.stat().st_mtime_ns <= source.stat().st_mtime_ns:
            continue
        if not all(dep in fresh
                   and olean.stat().st_mtime_ns > olean_of(dep).stat().st_mtime_ns
                   for dep in dependencies[module]):
            continue
        fresh.add(module)
    return fresh


def build(paths, dependencies, cwd, env, completed=frozenset()):
    # Compile a short chain under one queue lease. Independent chains can
    # acquire different slots. Release each lease before waiting for imports.
    pending = set(paths) - completed
    completed = set(completed)
    if pending:
        print(f"Skipping {len(paths) - len(pending)} up-to-date modules", flush=True)
    running = {}
    workers = min(4, int(env["CRNT_BUILD_SLOTS"]))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while pending or running:
            ready = sorted(m for m in pending if completed.issuperset(dependencies[m]))
            while ready and len(running) < workers:
                batch = [ready.pop(0)]
                pending.remove(batch[0])
                while len(batch) < 6:
                    available = completed.union(batch)
                    next_module = next((m for m in sorted(pending)
                                        if available.issuperset(dependencies[m])
                                        and not completed.issuperset(dependencies[m])), None)
                    if next_module is None:
                        break
                    batch.append(next_module)
                    pending.remove(next_module)
                cmd = [QUEUE, "lake", "env", sys.executable, "-B", __file__,
                       "--compile-batch", *batch]
                running[pool.submit(subprocess.run, cmd, cwd=cwd, env=env, check=True)] = batch
            if not running:
                raise ValueError(f"unresolved module imports: {sorted(pending)}")
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                future.result()
                completed.update(running.pop(future))


def audit(modules, cwd, env):
    # Query the imported environment to include instances, definitions, nested
    # namespaces and generated declarations as well as user-written theorems.
    program = "\n".join(f"import {module}" for module in modules) + r"""
import Lean

open W4Ionization.RealHamiltonian

#check H
#check E
#check HasEigenLeThreshold
#check real_hvz_mono
#check real_eigen_of_lt_threshold
#check real_lieb_bound
open OAI.CoulombAtom
noncomputable section
example : ∀ _Z N : ℕ, fermionSpace N →ₗ.[ℂ] fermionSpace N := H
example : ℕ → ℕ → ℝ := E
example : ℕ → ℕ → Prop := HasEigenLeThreshold

example : ∀ Z N : ℕ, 1 ≤ N → E Z N ≤ E Z (N-1) := real_hvz_mono
example : ∀ Z : ℕ, 1 ≤ Z → ∀ N : ℕ, 1 ≤ N →
    E Z N < E Z (N-1) → HasEigenLeThreshold Z N := real_eigen_of_lt_threshold
example : ∀ Z N : ℕ, 1 ≤ Z → (2 * Z + 1 : ℝ) ≤ N →
    E Z N = E Z (N-1) ∧ ¬ HasEigenLeThreshold Z N := real_lieb_bound

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    if !(`W4Ionization.RealHamiltonian).isPrefixOf mod then continue
    for decl in data.constants do
      let deps ← collectAxioms decl.name
      unless deps.all (fun n => #[`propext, `Classical.choice, `Quot.sound].contains n) do
        throwError "unexpected dependencies of {decl.name}: {deps}"
      if decl matches .thmInfo .. then
        unless decl.name.isInternalOrNum || isPrivateName decl.name do
          IO.println s!"THEOREM {mod} {decl.name}"
    IO.println s!"AUDITED {mod} {data.constants.size}"
"""
    with TemporaryDirectory() as temp:
        probe = Path(temp) / "Audit.lean"
        probe.write_text(program)
        result = subprocess.run([QUEUE, "lake", "env", "lean", "-DwarningAsError=true", probe],
                                cwd=cwd, env=env, stdout=subprocess.PIPE, text=True)
        if result.returncode:
            print(result.stdout, flush=True)
            result.check_returncode()
    names = {module: [] for module in modules}
    counts = {}
    for line in result.stdout.splitlines():
        if not line.startswith(("THEOREM ", "AUDITED ")):
            print(line, flush=True)
        if line.startswith("THEOREM "):
            _, module, name = line.split()
            names[module].append(name)
        if line.startswith("AUDITED "):
            _, module, count = line.split()
            counts[module] = int(count)
    if counts.keys() != names.keys() or not all(counts.values()):
        raise RuntimeError("incomplete declaration audit")
    print(f"Collected axioms for {sum(counts.values())} declarations in {len(counts)} modules. "
          f"Verifying {sum(map(len, names.values()))} public theorems.", flush=True)
    def verify_module(entry):
        module, theorems = entry
        if theorems:
            subprocess.run([ROOT / "scripts/verify_axioms.sh", module, *theorems],
                           cwd=cwd, env=env, check=True)
    with ThreadPoolExecutor(max_workers=min(4, int(env["CRNT_BUILD_SLOTS"]))) as pool:
        list(pool.map(verify_module, names.items()))
    print(f"Audited {sum(counts.values())} declarations in {len(counts)} modules. "
          f"Verified {sum(map(len, names.values()))} public theorems.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--incremental", action="store_true",
                        help="skip modules whose .olean is newer than source and imports")
    args = parser.parse_args()
    cwd = lake_root()
    env = os.environ.copy()
    env.setdefault("CRNT_BUILD_SLOTS", "8")
    env.update(CRNT_LEAN_THREADS="2", CRNT_LAKE_JOBS="1", PYTHONDONTWRITEBYTECODE="1")
    env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env["PATH"]
    lake_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                        cwd=cwd, env=env, text=True).strip()
    env["LEAN_PATH"] = str(OUTPUT) + os.pathsep + lake_path
    paths, dependencies = sources_and_dependencies()
    start = monotonic()
    completed = up_to_date(paths, dependencies) if args.incremental else frozenset()
    build(paths, dependencies, cwd, env, completed)
    print(f"Compiled {len(paths) - len(completed)} of {len(paths)} modules "
          f"in {monotonic() - start:.2f}s", flush=True)
    if args.audit:
        start = monotonic()
        audit(paths, cwd, env)
        print(f"Audit completed in {monotonic() - start:.2f}s", flush=True)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--compile-batch"]:
        compile_batch(sys.argv[2:])
    else:
        main()
