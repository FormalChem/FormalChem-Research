"""Build the two real-atom modules and verify their public theorems."""
import os
from pathlib import Path
import subprocess
from time import monotonic

from build_real_hamiltonian import OUTPUT, PREFIX, QUEUE, ROOT, build, lake_root
from build_real_hamiltonian import sources_and_dependencies, up_to_date


def main():
    start = monotonic()
    cwd = lake_root()
    env = os.environ.copy()
    env.setdefault("CRNT_BUILD_SLOTS", "8")
    env.update(CRNT_LEAN_THREADS="2", CRNT_LAKE_JOBS="1", PYTHONDONTWRITEBYTECODE="1")
    env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env["PATH"]
    env["LEAN_PATH"] = str(OUTPUT) + os.pathsep + subprocess.check_output(
        [QUEUE, "lake", "env", "printenv", "LEAN_PATH"], cwd=cwd, env=env, text=True
    ).strip()
    paths, deps = sources_and_dependencies()
    targets = [PREFIX + "." + name for name in ("Hydrogenic", "HeliumBridge")]
    build(paths, deps, cwd, env, up_to_date(paths, deps).difference(targets))
    print(f"Build took {monotonic() - start:.2f}s", flush=True)
    query = "\n".join(f"import {module}" for module in targets) + r"""
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless #[`W4Ionization.RealHamiltonian.Hydrogenic,
             `W4Ionization.RealHamiltonian.HeliumBridge].contains mod do continue
    for decl in data.constants do
      let deps ← collectAxioms decl.name
      unless deps.all (fun n => #[`propext, `Classical.choice, `Quot.sound].contains n) do
        throwError "unexpected dependencies of {decl.name}: {deps}"
      if decl matches .thmInfo .. then
        unless decl.name.isInternalOrNum || isPrivateName decl.name do
          IO.println s!"THEOREM {mod} {decl.name}"
"""
    result = subprocess.run([QUEUE, "lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=cwd, env=env, input=query, text=True, stdout=subprocess.PIPE)
    if result.returncode:
        print(result.stdout, flush=True)
        result.check_returncode()
    for module in targets:
        names = [line.split()[2] for line in result.stdout.splitlines()
                 if line.startswith(f"THEOREM {module} ")]
        if not names:
            raise RuntimeError(f"No public theorems in {module}")
        subprocess.run([ROOT / "scripts/verify_axioms.sh", module,
                        *names], cwd=cwd, env=env, check=True)
    print(f"Total time {monotonic() - start:.2f}s")


if __name__ == "__main__":
    main()
