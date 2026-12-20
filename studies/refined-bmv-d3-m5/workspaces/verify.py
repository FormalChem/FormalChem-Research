"""Build the standalone Refined BMV modules with the repository's Lake environment.

Run python3 -B studies/refined-bmv-d3-m5/workspaces/verify.py {core,r3,r5-sample,r5,alln}.
The full alln profile requires python-flint 0.9.0 and generates its certificate
sources under .lake. The r5-sample profile excludes the final row assembly.
On Linux with a low vm.max_map_count, install bubblewrap for the large alln imports.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[2]
BUILD = ROOT / ".lake" / "bmv"
SAMPLE = {"AffineCheck311_0", "AffineCheck221_32", "AffineCheck122_3_2_032_111"}


def lean_command(modules, writable=None):
    # These imports can exhaust the per-process mapping limit. Use the existing
    # small-object reader for both elaboration and the subsequent axiom audit.
    large = any(n in {"Phase4ABox", "AllNCubicMaster", "AllNCubicMasterSpec"} or
                (n.startswith("BoxTileShared") and n.endswith("Proof")) for n in modules)
    limit = Path("/proc/sys/vm/max_map_count")
    cmd = ["lean", "-j1"]
    if large and limit.is_file() and int(limit.read_text()) < 75000 and shutil.which("bwrap"):
        wrapper = [sys.executable, "-B", BASE / "lean_alln_box/small_imports.py",
                   "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc"]
        if writable:
            wrapper += ["--bind", writable, writable]
        return [*wrapper, "--", *cmd]
    return cmd


def generate():
    # The original generators write alongside their inputs. Keep all of those
    # writes out of the source tree, including the generated prefix modules.
    work = BUILD / "generated"
    for name in ("lean_alln", "lean_alln_master", "lean_alln_sparse", "lean_alln_box",
                 "phase4a_design", "all_n_cubic_complete", "all_n_cubic_v3"):
        source = BASE.parents[0] / "evidence" if name.startswith("all_n_cubic") else BASE
        dest = work / name
        dest.mkdir(parents=True, exist_ok=True)
        for pattern in ("*.py", "*.lean", "certificate_tight_strips.json"):
            for src in (source / name).glob(pattern):
                shutil.copy2(src, dest)
    prefix = work / "lean_alln" / ".olean_alln"
    prefix.mkdir(exist_ok=True)
    for script in ("lean_alln/generate_prefix.py", "lean_alln_master/generate_all.py"):
        subprocess.run([sys.executable, "-B", script], cwd=work, check=True)
    return (prefix, work / "lean_alln_sparse", work / "lean_alln_box")


def imports(path):
    with path.open() as stream:
        for line in stream:
            if line.startswith(("namespace ", "set_option ", "open ", "def ", "theorem ")):
                break
            if line.startswith("import "):
                for name in line.partition("--")[0].split()[1:]:
                    if name.partition(".")[0] not in {"Lean", "Mathlib", "Std", "Init"}:
                        yield name


def build(sources, targets, jobs):
    graph = {}
    pending = list(targets)
    while pending:
        name = pending.pop()
        if name not in graph:
            graph[name] = list(imports(sources[name]))
            pending.extend(graph[name])
    order = TopologicalSorter(graph)
    order.prepare()
    lock_time = max((ROOT / f).stat().st_mtime_ns for f in ("lean-toolchain", "lake-manifest.json"))

    def compile_module(name):
        path = sources[name]
        obj = BUILD / f"{name}.olean"
        inputs = [path, *(BUILD / f"{dep}.olean" for dep in graph[name])]
        if obj.exists() and obj.stat().st_mtime_ns > max(lock_time, *(p.stat().st_mtime_ns for p in inputs)):
            return
        print(f"[build] {name}", flush=True)
        with TemporaryDirectory(dir=BUILD) as tmp:
            output = Path(tmp) / obj.name
            subprocess.run([*lean_command([name], tmp), "-R", path.parent, "-o", output, path],
                           check=True)
            output.replace(obj)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        running = {}
        ready = []
        while order.is_active():
            ready.extend(order.get_ready())
            while ready and len(running) < jobs:
                name = ready.pop()
                running[pool.submit(compile_module, name)] = name
            for future in wait(running, return_when=FIRST_COMPLETED).done:
                future.result()
                order.done(running.pop(future))
    print(f"[built] {len(graph)} modules including dependencies", flush=True)


def spec_pairs(targets):
    # Phase 5 spec names mirror the implementation namespace. The cubic
    # assembly uses short aliases in MasterSpec instead.
    for phase, folder in (("Phase5R3", "lean_phase5_r3"), ("Phase5R5", "lean_phase5_r5")):
        if phase + "Spec" not in targets:
            continue
        spec = BASE / folder / (phase + "Spec.lean")
        for name in re.findall(r"^theorem (\w+)", spec.read_text(), re.MULTILINE):
            if phase == "Phase5R5" and name == "zipAdd_nil_left":
                continue  # Local helper in the specification itself.
            ns = "RefinedBMV." + phase
            yield f"{ns}.{name}", f"{ns}.Spec.{name}"
    if "AllNCubicMasterSpec" in targets:
        for alias, name in (
            ("lcut", "phase4a_lcut_eq"), ("kcut", "phase4a_kcut_eq"),
            ("cubic", "refinedBMV_all_n_cubic_unconditional"),
            ("cubicE", "conjectureE_all_n_allDim_cubic"),
            ("cubicL", "conjectureL_all_n_allDim_cubic"),
            ("cubicLSwap", "conjectureL_all_m_allDim_cubic"),
        ):
            yield "RefinedBMV.AllNCubic." + name, "MasterSpec." + alias


def audit(targets):
    # Use Lean's transitive collector, including private and generated theorems.
    program = "".join(f"import {name}\n" for name in targets) + """
import Lean
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  for m in #[MODULES] do
    let some idx := env.getModuleIdx? m | throwError "missing {m}"
    for ci in env.header.moduleData[idx.toNat]!.constants do
      unless ci matches .thmInfo _ do continue
      let deps ← collectAxioms ci.name
      for ax in deps do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "unexpected dependency of {ci.name}: {ax}"
      checked := checked + 1
      IO.println s!"[audit] {m} {ci.name} {deps}"
  IO.println s!"[verified] {checked} theorem constants"
""".replace("MODULES", ",".join("`" + name for name in targets))
    pairs = ", ".join(f"(`{name}, `{spec})" for name, spec in spec_pairs(targets))
    if pairs:
        program += """
  for (n, s) in #[PAIRS] do
    let .thmInfo decl ← getConstInfo n | throwError "not a theorem: {n}"
    let .thmInfo spec ← getConstInfo s | throwError "not a theorem: {s}"
    unless ← liftTermElabM (Meta.isDefEq decl.type spec.type) do
      throwError "type mismatch: {n} and {s}"
    IO.println s!"[spec] {n} {← collectAxioms n}"
""".replace("PAIRS", pairs)
    subprocess.run([*lean_command(targets), "--stdin"], input=program, text=True, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("profile", choices=("core", "r3", "r5-sample", "r5", "alln"))
    parser.add_argument("-j", "--jobs", type=int, default=2)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    os.chdir(ROOT)
    BUILD.mkdir(parents=True, exist_ok=True)
    deps = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    os.environ.update(LEAN_PATH=str(BUILD) + os.pathsep + deps, PYTHONDONTWRITEBYTECODE="1",
                      LEAN_NAT_MAX_SIZE="1073741824")
    sources = {p.stem: p for p in BASE.glob("lean*/*.lean")}
    directory = {"core": "lean", "r3": "lean_phase5_r3", "r5": "lean_phase5_r5",
                 "r5-sample": "lean_phase5_r5", "alln": "lean_alln_master"}[args.profile]
    targets = sorted(n for n, p in sources.items() if p.parent.name == directory)
    if args.profile == "r5-sample":
        targets = [n for n in targets if n in SAMPLE or (
            not n.startswith(("AffineCheck", "AffineCertified")) and
            n not in {"CertifiedRows", "Phase5R5Master", "Phase5R5Spec"})]
    if args.profile == "alln":
        for folder in generate():
            for path in folder.glob("*.lean"):
                sources.setdefault(path.stem, path)
    build(sources, targets, args.jobs)
    audit(targets)


if __name__ == "__main__":
    main()
