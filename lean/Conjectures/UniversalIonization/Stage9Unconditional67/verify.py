"""Build Stage 9 and its read-only imports, then audit all W4 declarations."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parents[2]
REPO_ROOT = HERE.parents[3]
FLAGS = ["-DwarningAsError=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
AUDIT = """
import Lean
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut allDeps : Std.HashSet Name := {}
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`Conjectures.UniversalIonization).isPrefixOf mod do continue
    let mut publicCount := 0
    let mut theorems := 0
    let mut unique := 0
    for decl in data.constants do
      let n := decl.name
      let deps ← Lean.collectAxioms n
      for dep in deps do allDeps := allDeps.insert dep
      unless deps.all (fun a => #[`propext, `Classical.choice, `Quot.sound].contains a) do
        throwError "unexpected dependencies of {n}: {deps}"
      if !seen.contains n then unique := unique + 1
      seen := seen.insert n
      if decl matches .thmInfo .. then
        theorems := theorems + 1
        if !n.isInternalOrNum && !isPrivateName n then publicCount := publicCount + 1
    IO.println s!"MODULE {mod} {data.constants.size} {unique} {theorems} {publicCount}"
  IO.println s!"Lean.collectAxioms unique={seen.size} union={allDeps.toList} nonstandard=0"
open W4Ionization.Unconditional
#check universal_ionization_67_from_stage7_interface
#check universal_ionization_67_refined
#check real_asymptotic_neutrality_67_from_stage7
#print axioms universal_ionization_67_from_stage7_interface
#print axioms universal_ionization_67_refined
#print axioms real_asymptotic_neutrality_67_from_stage7
"""


def run(research, objects, jobs, reuse=False):
    if (research / "lean/Conjectures").is_dir():
        research = research / "lean"
    packages = REPO_ROOT / ".lake/packages"
    env = dict(os.environ, LEAN_NUM_THREADS="4", LEAN_PATH=os.pathsep.join(
        map(str, [objects, *sorted(packages.glob("*/.lake/build/lib/lean"))])))
    sources, graph = {}, {}

    def insert(module):
        if module in graph:
            return
        base = LEAN_ROOT if module.startswith("Conjectures.UniversalIonization.Stage9") else research
        source = base.joinpath(*module.split(".")).with_suffix(".lean")
        sources[module] = (base, source)
        graph[module] = re.findall(r"^import (Conjectures\.[^\s]+)", source.read_text(), re.M)
        for dep in graph[module]:
            insert(dep)

    for source in sorted([*HERE.glob("*.lean"),
                          *(research / HERE.parent.relative_to(LEAN_ROOT) / "Stage8Sublinear67").glob("*.lean")]):
        base = LEAN_ROOT if source.parent == HERE else research
        insert(".".join(source.relative_to(base).with_suffix("").parts))

    def output(module):
        return objects.joinpath(*module.split(".")).with_suffix(".olean")

    def compile_one(module):
        base, source = sources[module]
        target = output(module)
        target.parent.mkdir(parents=True, exist_ok=True)
        if reuse and target.exists() and target.stat().st_mtime_ns > max(
                p.stat().st_mtime_ns for p in [source, *map(output, graph[module])]):
            return
        # The archived Stage 7 snapshot contains deprecated names and unused tactics.
        options = ["-Dlinter.all=false"] if ".Stage7." in module else []
        subprocess.run(["lean", *FLAGS, *options, "-R", base, "-o", target, source],
                       check=True, cwd=REPO_ROOT, env=env)
        print("compiled", module, flush=True)

    order = TopologicalSorter(graph)
    order.prepare()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        running = {}
        while order.is_active():
            for module in order.get_ready():
                running[pool.submit(compile_one, module)] = module
            for task in wait(running, return_when=FIRST_COMPLETED)[0]:
                task.result()
                order.done(running.pop(task))
    imports = "".join(f"import {name}\n" for name in sorted(graph))
    subprocess.run(["lean", *FLAGS, "--stdin"], input=imports + AUDIT,
                   check=True, text=True, cwd=REPO_ROOT, env=env)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("research", type=Path, help="read-only FormalChem-Research checkout")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    with TemporaryDirectory(dir=REPO_ROOT / ".lake") as tmp:
        run(args.research.resolve(), Path(tmp), args.jobs)
