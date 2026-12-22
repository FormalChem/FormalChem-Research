"""Clean Lean 4.36.0 verification. Supply LAKE_PACKAGES and optionally --archives DIR.

The separation and Gram covers are generated on every run. Use --clusters
with a morse3d archive directory for the critical boxes and seven-point census. The
M8 archive run reports graph and floor proofs separately from conditional
branch replays. Metrics use Linux wait4 for each single-threaded Lean child.
"""
import argparse
from collections import defaultdict
import concurrent.futures as cf
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

from generate_shards import generate, gram_masks
from separation_cover import emit_cover
from cluster_charts import emit_charts
from projection_data import emit_projections
from seven_shards import emit_seven, joint_result

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[3]
LEAN_ROOT = REPO_ROOT / "lean"
MORSE_DIR = Path("Conjectures/MorseAnd2DLJ")
LEAN = Path.home() / ".elan/bin/lean"
FLAGS = ["-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
IMPORTS = re.compile(r"^import\s+([\w.]+)", re.M)
BAD = re.compile(r"\b(sorry|admit|axiom|native_decide|ofReduceBool|unsafe|implemented_by|extern|"
                 r"partial|sorryAx|trustCompiler)\b")
BASE = ["GeneralSoundnessKernel", "GeneralRigidityUniqueness", "MorseSeparationAndTransition"]


def audit(files, tmp, workspace):
    modules = sorted(files)
    commands = "".join(f"import {m}\n" for m in modules)
    exports = []
    for name in modules:
        path = files[name][1]
        src = path.read_text()
        if BAD.search(src):
            raise ValueError(f"forbidden source construct in {path}")
        if path.parent in (workspace, tmp):
            # Keep names of exported methods in nested namespaces. All of the
            # verified modules use Morse8 as their outer namespace.
            namespaces = []
            for kind, decl in re.findall(r"^(namespace|end|theorem)[ \t]+([\w.]+)", src, re.M):
                if kind == "namespace":
                    namespaces.append(decl)
                elif kind == "end":
                    if namespaces and namespaces[-1] == decl:
                        namespaces.pop()
                else:
                    exports.append(".".join([*namespaces[1:], decl]))
    print(f"scan Lean={len(files)} exports={len(exports)} forbidden=0", flush=True)
    commands += """
import Lean
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := ("__MODULES__".splitOn " ").map String.toName
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen := NameSet.empty
  let mut found := NameSet.empty
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mods.contains mod then
      found := found.insert mod
      if data.constNames.isEmpty then throwError "empty module {mod}"
      for name in data.constNames do
        let some ci := env.find? name | throwError "missing declaration {name}"
        if name.toString.endsWith "._unsafe_rec" then throwError "runtime auxiliary {name}"
        if let .defnInfo d := ci then
          if d.safety == .partial then throwError "partial declaration {name}"
        if ci.isUnsafe then throwError "unsafe declaration {name}"
        if let .axiomInfo _ := ci then throwError "local axiom {name}"
        count := count + 1
        for dep in ← collectAxioms name do
          unless allowed.contains dep do throwError "nonstandard dependency {dep} in {name}"
          seen := seen.insert dep
  for m in mods do
    unless found.contains m do throwError "missing module {m}"
  IO.println s!"Lean.collectAxioms modules={mods.length} declarations={count} axioms={seen.toArray.qsort Name.lt} nonstandard=0 unsafe=0 runtime_auxiliaries=0"
"""
    commands = commands.replace("__MODULES__", " ".join(modules))
    commands += "".join(f"#print axioms Morse8.{n}\n" for n in exports)
    graph_proofs = sorted(n for n in exports if re.fullmatch(r"graph_[0-9]+", n))
    for mask in (0, 1, 390):
        if f"graph_{mask}" not in graph_proofs:
            continue
        conclusion = ("Morse8.Localized X (Morse8.reference Morse8.centreLarger) Morse8.limitsLarger.distance"
                      if mask == 390 else "False")
        commands += f"""
example : ∀ X : Morse8.Shape, Morse8.Physical {mask} X → {conclusion} := Morse8.graph_{mask}
"""
    for proof in ("graph_0", "graph_1", "graph_390", "candidate_closed", "localizedBox_sound"):
        if proof not in exports:
            continue
        commands += f"""
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut pending := [``Morse8.{proof}]
  let mut visited : Std.HashSet Name := {{}}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if visited.contains name then continue
    visited := visited.insert name
    if name == ``Morse8.Projected.support then
      throwError "{proof} depends on Projected.support"
    let some ci := env.find? name | throwError "missing dependency {{name}}"
    for dep in ci.getUsedConstantsAsSet do
      if !visited.contains dep then pending := dep :: pending
  IO.println s!"Morse8.{proof} dependencies={{visited.size}} Projected.support=0"
"""
    for theorem in ("strong_separation", "seven_floor_from_leaves", "candidate_leaves",
                    "candidate_floor7", "seven_floor", "seven_floor_from_graphs", "smaller_of_localization",
                    "leaves8752", *graph_proofs, "unique_if_closed", "unique_from_seven_cases",
                    "unique_from_remaining_graphs", "remaining_of_graph_390", "candidate_closed", "unique_unconditional"):
        if theorem in exports:
            commands += f"#check Morse8.{theorem}\n"
    path = tmp / "Audit.lean"
    path.write_text(commands)
    return path


def build(tmp, env, jobs, shards):
    # Lean resolves symlinks before checking -R. Stage byte copies under the
    # original module hierarchy so the audit reads exactly what Lean compiles.
    src_root = tmp / "src"
    workspace = src_root / MORSE_DIR / HERE.name
    workspace.mkdir(parents=True)
    for source in sorted(HERE.glob("*.lean")):
        shutil.copyfile(source, workspace / source.name)
    paths = [(LEAN_ROOT, LEAN_ROOT / MORSE_DIR / f"{n}.lean") for n in BASE]
    paths.extend((src_root, p) for p in sorted(workspace.glob("*.lean")))
    files = {".".join(p.relative_to(root).with_suffix("").parts): (root, p) for root, p in paths}
    meta = {r["module"]: r for r in shards}
    files.update({n: (tmp, tmp / f"{n}.lean") for n in meta})
    meta["Conjectures.MorseAnd2DLJ.Morse8Lean.GramRoots"] = dict(
        scope="physical_gram", records=len(gram_masks()))
    files["Audit"] = (tmp, audit(files, tmp, workspace))
    dependencies = {n: set(IMPORTS.findall(p.read_text())) & files.keys()
                    for n, (_, p) in files.items()}
    stats = defaultdict(list)

    def compile_one(name):
        root, src = files[name]
        obj = tmp / (name.replace(".", "/") + ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        cmd = list(map(str, [LEAN, *FLAGS, "-R", root, "-o", obj, src]))
        log = obj.with_suffix(".log")
        begin = time.monotonic()
        with log.open("wb") as out:
            pid = os.posix_spawn(str(LEAN), cmd, env, file_actions=[
                (os.POSIX_SPAWN_DUP2, out.fileno(), 1),
                (os.POSIX_SPAWN_DUP2, out.fileno(), 2)])
            _, status, usage = os.wait4(pid, 0)
        wall = time.monotonic() - begin
        cpu = usage.ru_utime + usage.ru_stime
        peak = usage.ru_maxrss
        msg = log.read_text()
        rec = meta.get(name, {})
        n = rec.get("records", 0)
        rate = f" cpu_s_per_1000={cpu*1000/n:.6f}" if n else ""
        print(f"{name} records={n} wall_s={wall:.3f} cpu_s={cpu:.6f}{rate} peak_KiB={peak} "
              f"exit={os.waitstatus_to_exitcode(status)}", flush=True)
        if msg:
            print(msg, end="", flush=True)
        if status or not obj.is_file() or re.search(r"\b(?:warning|error)(?:\([^)]*\))?:", msg):
            raise RuntimeError(f"Lean failed: {name}")
        if name == "Audit" and "nonstandard=0" not in msg:
            raise RuntimeError("missing dependency audit")
        return rec.get("scope", "core"), (n, cpu, peak)

    pending, done, running = set(files), set(), {}
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            ready = sorted((m for m in pending if dependencies[m] <= done),
                           key=lambda m: (m not in ("Tables",) and not m.startswith("Conjectures."),
                                          -meta.get(m, {}).get("records", 0), m))
            for m in ready[:jobs-len(running)]:
                pending.remove(m)
                running[pool.submit(compile_one, m)] = m
            if not running:
                raise RuntimeError(f"cyclic dependencies: {pending}")
            for future in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
                scope, row = future.result()
                stats[scope].append(row)
                done.add(running.pop(future))
    for scope, rows in sorted(stats.items()):
        total = sum(n for n, _, _ in rows)
        seconds = sum(cpu for _, cpu, _ in rows)
        peak = max(rss for _, _, rss in rows)
        rate = f" cpu_s_per_1000={seconds*1000/total:.6f}" if total else ""
        print(f"{scope} modules={len(rows)} records={total} cpu_s={seconds:.6f}{rate} peak_KiB={peak}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packages", type=Path, nargs="?", default=REPO_ROOT / ".lake/packages")
    parser.add_argument("--archives", type=Path)
    parser.add_argument("--clusters", type=Path, help="morse3d directory with base and M7 candidate archives")
    parser.add_argument("-j", type=int, choices=range(1, 17), default=1)
    parser.add_argument("--archive-jobs", type=int, choices=range(1, 13),
                        help="archive decompression processes (default min(j, 12))")
    args = parser.parse_args()
    os.environ.update(LEAN_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
                      PYTHONDONTWRITEBYTECODE="1", ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0")
    packages = args.packages.resolve(strict=True)
    libs = sorted(packages.glob("*/.lake/build/lib/lean"))
    if not (packages / "mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
        raise SystemExit("prebuilt mathlib required")
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="morse8-") as dest:
        tmp = Path(dest)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tmp, *libs])))
        version = subprocess.check_output([LEAN, "--version"], env=env, text=True).strip()
        if "version 4.36.0," not in version:
            raise RuntimeError(version)
        print(version, flush=True)
        print("record units: conditional_projected=terminals physical_projected=archive_terminals "
              "physical_orbit=quadratic_cells physical_gram=graphs force_matrix=roots "
              "force_marginals=intervals", flush=True)
        shards = emit_cover(tmp)
        shards.extend(emit_projections(tmp))
        if args.clusters:
            shards.extend(emit_charts(args.clusters, tmp))
            shards.extend(emit_seven(args.clusters, tmp))
        if args.archives:
            report = generate(args.archives, tmp, min(args.archive_jobs or 12, args.j))
            shards.extend(report["shards"])
            if args.clusters:
                shards.append(joint_result(tmp, report["high_degree"]))
            print(f"generation_wall_s={time.monotonic()-start:.3f}", flush=True)
        build(tmp, env, args.j, shards)
    print(f"wall_s={time.monotonic()-start:.3f} workers={args.j} errors=0 warnings=0 nonstandard=0")


if __name__ == "__main__":
    main()
