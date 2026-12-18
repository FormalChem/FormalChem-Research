"""Clean, dependency-ordered kernel build of the Stage 7C development."""
import argparse
import concurrent.futures as cf
import os
from pathlib import Path
import re
import resource
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
ROOT = BASE.parents[1]
FLAGS = ["-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
VERSION = "4.36.0"


def sources():
    result = {}
    for root, sub in [(BASE / "SchurPSD/lean", "."), (BASE, "Stage7BridgeRepair"), (BASE, HERE.name)]:
        for f in sorted((root / sub).rglob("*.lean")):
            name = ".".join(f.relative_to(root).with_suffix("").parts)
            result[name] = root, f
    return result


def environment(tmp, packages):
    dirs = sorted(packages.glob("*/.lake/build/lib/lean"))
    if not (packages / "mathlib/.lake/build/lib/lean/Mathlib").is_dir():
        raise SystemExit("missing prebuilt mathlib in --packages")
    return dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tmp, *dirs])),
                PATH=str(Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"],
                LEAN_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
                PYTHONDONTWRITEBYTECODE="1")


def build(tmp, env, files, workers):
    peaks = {}

    def compile_one(name):
        root, path = files[name]
        obj = tmp / (name.replace(".", "/") + ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        start = time.monotonic()
        meter = obj.with_suffix(".rss")
        proc = subprocess.run(["/usr/bin/time", "-f", "%M", "-o", meter,
                               "lean", *FLAGS, "-R", root, "-o", obj, path], env=env,
                              cwd=ROOT, text=True, capture_output=True)
        peaks[name] = int(meter.read_text().splitlines()[-1])
        print(f"{name} {time.monotonic()-start:.2f}s peak_KiB={peaks[name]} exit={proc.returncode}",
              flush=True)
        if proc.stdout or proc.stderr:
            print(proc.stdout, proc.stderr, flush=True)
        if proc.returncode or not obj.is_file() or re.search("warning:|error:", proc.stdout + proc.stderr):
            raise RuntimeError(name)

    deps = {n: set(re.findall(r"^import\s+([\w.]+)", f.read_text(), re.M)) & files.keys()
            for n, (_, f) in files.items()}
    # Start the largest independent shards first, alongside the analytic prerequisites.
    sizes = {n: path.stat().st_size for n, (_, path) in files.items()}
    done, pending, active = set(), set(files), {}
    with cf.ThreadPoolExecutor(workers) as pool:
        while pending or active:
            ready = sorted((n for n in pending if deps[n] <= done),
                           key=lambda n: (n.startswith("Stage7CClosure"),
                                          bool(re.fullmatch(r"Stage7CClosure\.(?:SignedBatch|SignedColumns)[0-9]+", n)),
                                          -sizes[n], n))
            for name in ready[:workers-len(active)]:
                pending.remove(name)
                active[pool.submit(compile_one, name)] = name
            if not active:
                raise RuntimeError(f"import cycle: {pending}")
            for future in cf.wait(active, return_when=cf.FIRST_COMPLETED).done:
                future.result()
                done.add(active.pop(future))
    return peaks


def dependencies(files, targets):
    todo, closure = list(targets), {}
    while todo:
        n = todo.pop()
        if n not in closure:
            closure[n] = files[n]
            todo.extend(set(re.findall(r"^import\s+([\w.]+)", files[n][1].read_text(), re.M)) & files.keys())
    return closure


def audit(tmp, env, modules):
    path = tmp / "Audit.lean"
    imports = "".join(f"import {m}\n" for m in modules)
    # Thousands of name literals exceed the code generator's recursive
    # inlining limit. Parse the same module list once at command execution.
    names = '"' + " ".join(modules) + '"'
    path.write_text(imports + """
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := (""" + names + """.splitOn " ").toArray.map String.toName
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  let mut seen := NameSet.empty
  let mut origins := NameSet.empty
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if targets.contains mod then
      origins := origins.insert mod
      if data.constNames.isEmpty then throwError "empty module {mod}"
      for name in data.constNames do
        let some ci := env.find? name | throwError "missing declaration {name}"
        if ci.isUnsafe then
          -- Lean generates these constructor-index implementations in the prerequisites.
          -- Still inspect their dependencies, and reject every such declaration in Stage 7C.
          unless [`PerdewSunSchurPSD.ModMode.ctorIdx._impl, `PerdewSunSchurPSD6.CMode.ctorIdx._impl,
                  `PerdewSunSchurPSD6.TailBranch.ctorIdx._impl].contains name do
            throwError "unsafe declaration {name}"
          IO.println s!"compiler-generated prerequisite {name}"
        if let .axiomInfo _ := ci then throwError "axiom {name}"
        count := count + 1
        for a in ← Lean.collectAxioms name do
          unless allowed.contains a do throwError "unexpected axiom {a} in {name}"
          seen := seen.insert a
  for m in targets do
    unless origins.contains m do throwError "missing module {m}"
  IO.println s!"Lean.collectAxioms modules={targets.size} declarations={count} axioms={seen.toArray.qsort Name.lt} nonstandard=0"
""")
    for name in ("Stage7C.slowest", "Stage7C.direct", "Stage7C.compact_ok", "Stage7C.budget",
                 "Stage7C.targets", "Stage7C.thresholds", "Stage7C.tail_checks",
                 "Stage7C.tail_unconditional", "Stage7C.certified_interior", "Stage7C.interior_of_remaining",
                 "Stage7C.Reflect.interior_checks", "Stage7C.bridge_of_remaining",
                 "Stage7C.exchange_of_remaining", "Stage7C.unpolarized_of_remaining",
                 "Stage7C.Dyad.lag_majorant", "Stage7C.Dyad.refined_all",
                 "Stage7C.refined_interior", "Stage7C.remaining_of_refined",
                 "Stage7C.bridge_of_refined", "Stage7C.exchange_of_refined",
                 "Stage7C.unpolarized_of_refined",
                 "Stage7C.Signed.coefficient_has", "Stage7C.Signed.scaled_direct",
                 "Stage7C.Signed.direct_le", "Stage7C.Signed.rect_sound",
                 "Stage7C.Signed.checked", "Stage7C.signed_interior", "Stage7C.refined_of_7c4",
                 "Stage7C.bridge_of_7c4", "Stage7C.exchange_of_7c4", "Stage7C.unpolarized_of_7c4",
                 "Stage7C.factored_interior", "Stage7C.signed_of_7c5",
                 "Stage7C.bridge_of_7c5", "Stage7C.exchange_of_7c5", "Stage7C.unpolarized_of_7c5",
                 "Stage7C.full_interior", "Stage7C.factored_of_7c6",
                 "Stage7C.bridge_of_7c6", "Stage7C.exchange_of_7c6", "Stage7C.unpolarized_of_7c6",
                 "Stage7C.General.fee_le", "Stage7C.General.piece_sound",
                 "Stage7C.general_interior", "Stage7C.full_of_7c7",
                 "Stage7C.bridge_of_7c7", "Stage7C.exchange_of_7c7", "Stage7C.unpolarized_of_7c7",
                 "Stage7C.bridge", "Stage7C.exchange", "Stage7C.unpolarized"):
        with path.open("a") as out:
            print(f"#print axioms {name}", file=out)
    with path.open("a") as out:
        if "Stage7CClosure.Sign80" in modules:
            for name in ("direct_nonpos", "Packed.signed_panel", "Lobatto.tile_nonpos",
                         "Lobatto.complete"):
                print(f"#print axioms Stage7C.Sign80.{name}", file=out)
        for module in modules:
            match = re.fullmatch(r"Stage7CClosure\.Reduced7C(\d+)", module)
            if match and int(match[1]) >= 8:
                suffix = "of_7c" + match[1]
            elif module == "Stage7CClosure.Unconditional":
                suffix = "unconditional"
            else:
                continue
            names = ["bridge", "exchange", "unpolarized"]
            if not match or int(match[1]) >= 11:
                names += ["reduced_slice", "extended_exchange"]
            if suffix == "unconditional":
                names += ["extended_unpolarized", "remaining_sign"]
            for name in names:
                print(f"#print axioms Stage7C.{name}_{suffix}", file=out)
        if "Stage7CClosure.UnconditionalTraceClass" in modules:
            for name in (
                "C_pos",
                "countable_extended_exchange_unconditional",
                "countable_extended_unpolarized_unconditional",
                "countable_exchange_unconditional",
                "countable_unpolarized_unconditional",
                "traceClass_exchange_unconditional",
                "traceClass_unpolarized_unconditional",
                "compact_operator_exchange_unconditional",
                "traceClass_operator_exchange_unconditional",
            ):
                print(f"#print axioms Stage7C.{name}", file=out)
    subprocess.run(["lean", *FLAGS, path], env=env, cwd=ROOT, check=True)


def scan(files):
    bad = re.compile(r"\b(sorry|admit|axiom|native_decide|ofReduceBool|trustCompiler|unsafe|implemented_by|extern|partial|sorryAx)\b")
    private = re.compile(r"/(?:home|mnt|Users|private|tmp|root)/")
    for path in [f for _, f in files.values()] + sorted(HERE.glob("*.py")):
        content = path.read_text()
        if private.search(content) or (path.suffix == ".lean" and bad.search(content)):
            raise SystemExit(f"source scan failed: {path.name}")
    print(f"scan Lean={len(files)} forbidden=0 privacy=0", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packages", type=Path, nargs="?", default=ROOT / ".lake/packages")
    parser.add_argument("-j", "--workers", type=int, choices=range(1, 33), default=12)
    parser.add_argument("--staged-workers", type=int, choices=range(1, 33),
                        help="limit concurrency during the preliminary staged build")
    parser.add_argument("--staged", action="store_true",
                        help="build the 7C-7 prerequisites first, then read one line before discovering the extension")
    args = parser.parse_args()
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="stage7c-") as temp:
        tmp = Path(temp)
        env = environment(tmp, args.packages.resolve(strict=True))
        version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True, env=env)
        print(version.strip(), flush=True)
        if "version " + VERSION + "," not in version:
            raise SystemExit("unexpected Lean version")
        base = dependencies(sources(), ["Stage7BridgeRepair.S7Assembly",
                                       "PerdewSunSchurPSD.M1MellinCertDataRadial"])
        new = {n: info for n, info in sources().items() if n.startswith("Stage7CClosure.")}
        peaks = {}
        if args.staged:
            first = dependencies(base | new, ["Stage7CClosure.Reduced7C7"])
            frozen = {k: f.read_bytes() for k, (_, f) in first.items()}
            scan(first)
            peaks.update(build(tmp, env, first, args.staged_workers or args.workers))
            input("7C-7 compiled. Press return to include remaining modules.\n")
            new = {n: info for n, info in sources().items() if n.startswith("Stage7CClosure.")}
            for k, data in frozen.items():
                if (base | new)[k][1].read_bytes() != data:
                    raise RuntimeError(f"source changed during build: {k}")
        scan(base | new)
        peaks.update(build(tmp, env, {n: f for n, f in (base | new).items() if n not in peaks},
                           args.workers))
        peaks = {n: peaks[n] for n in new}
        shard = max(rss for n, rss in peaks.items() if re.fullmatch(
            r"Stage7CClosure\.(?:Cover|TailSlabs|InteriorBatch|RefinedBatch|SignedBatch|SignedColumns|"
            r"FactoredBatch|FactoredTable|FactoredRadial|FullTable|FullRadial|FullBatch|FullGram|"
            r"GeneralTable|GeneralWindows|GeneralRadial|GeneralBatch|Sign80Nodes|Sign80Checks|"
            r"Adaptive(?:Table|Radial|Batch|Windows|Basis|Columns|Fine|Range))[0-9]+", n))
        print(f"shard_peak_KiB={shard} stage7c_peak_KiB={max(peaks.values())}", flush=True)
        audit(tmp, env, sorted(base | new))
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        print(f"prerequisites={len(base)} stage7c={len(new)} workers={args.workers} "
              f"wall_s={time.monotonic()-start:.2f} peak_KiB={peak} errors=0 warnings=0")


if __name__ == "__main__":
    main()
