"""Clean, dependency-ordered kernel build of the Stage 8 development."""
import argparse
import concurrent.futures as cf
import os
from pathlib import Path
import re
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
    for root, sub in [(BASE / "SchurPSD/lean", "."), (BASE, HERE.name)]:
        for f in sorted((root / sub).rglob("*.lean")):
            name = ".".join(f.relative_to(root).with_suffix("").parts)
            result[name] = root, f
    result["Stage7CClosure.TraceClass"] = BASE, BASE / "Stage7CClosure/TraceClass.lean"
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
    peaks, elapsed = {}, {}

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
        elapsed[name] = time.monotonic() - start
        print(f"{name} {elapsed[name]:.2f}s peak_KiB={peaks[name]} exit={proc.returncode}",
              flush=True)
        if proc.stdout or proc.stderr:
            print((proc.stdout + proc.stderr).replace(str(ROOT) + os.sep, "").replace(str(tmp) + os.sep, ""), flush=True)
        if proc.returncode or not obj.is_file() or re.search("warning:|error:", proc.stdout + proc.stderr):
            raise RuntimeError(name)

    deps = {n: set(re.findall(r"^import\s+([\w.]+)", f.read_text(), re.M)) & files.keys()
            for n, (_, f) in files.items()}
    sizes = {n: path.stat().st_size for n, (_, path) in files.items()}
    done, pending, active = set(), set(files), {}
    with cf.ThreadPoolExecutor(workers) as pool:
        while pending or active:
            ready = sorted((n for n in pending if deps[n] <= done),
                           key=lambda n: (-sizes[n], n))
            free = min(workers, 3) - sum(".Core." not in n for n in active.values())
            for name in ready:
                if len(active) >= workers:
                    break
                if ".Core." not in name:
                    if free <= 0:
                        continue
                    free -= 1
                pending.remove(name)
                active[pool.submit(compile_one, name)] = name
            if not active:
                raise RuntimeError(f"import cycle: {pending}")
            for future in cf.wait(active, return_when=cf.FIRST_COMPLETED).done:
                future.result()
                done.add(active.pop(future))
    for pattern, n, label, shards in [
        (r"RootsD128_\d+", 1200, "root", 8),
        (r"AxisRadial\d+|AxisAngular\d+", 74, "basis_row", 49),
        (r"SimpleD128", 652, "unsplit_simple_leaf", 1),
        (r"LeavesD128_\d+", 548, "packed_base_and_basic_tree", 24),
        (r"ProfileD128_\d+_\d+", 3322, "profile_leaf", 43),
        (r"SimpleD128|LeavesD128_\d+|ProfileD128_\d+_\d+", 4316, "leaf_including_base", 68),
    ]:
        times = [duration for module, duration in elapsed.items()
                 if re.fullmatch(pattern, module.split(".")[-1])]
        if len(times) == shards:
            print(f"{label} count={n} worker_wall_s={sum(times):.3f} "
                  f"ms_per_{label}={1000*sum(times)/n:.3f}", flush=True)
    print(f"build_worker_wall_s={sum(elapsed.values()):.3f}", flush=True)
    return peaks


def dependencies(files, targets):
    todo, closure = list(targets), {}
    while todo:
        n = todo.pop()
        if n not in closure:
            closure[n] = files[n]
            todo.extend(set(re.findall(r"^import\s+([\w.]+)", files[n][1].read_text(), re.M)) & files.keys())
    return closure


def audit(tmp, env, modules, headlines):
    path = tmp / "Audit.lean"
    imports = "".join(f"import {m}\n" for m in modules)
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
          throwError "unsafe declaration {name}"
        if let .axiomInfo _ := ci then throwError "axiom {name}"
        count := count + 1
        for a in ← Lean.collectAxioms name do
          unless allowed.contains a do throwError "unexpected axiom {a} in {name}"
          seen := seen.insert a
  for m in targets do
    unless origins.contains m do throwError "missing module {m}"
  IO.println s!"Lean.collectAxioms modules={targets.size} declarations={count} axioms={seen.toArray.qsort Name.lt} nonstandard=0"
""")
    with path.open("a") as out:
        for name in headlines:
            print(f"#check Stage8Universal.{name}", file=out)
            print(f"#print axioms Stage8Universal.{name}", file=out)
    result = subprocess.run(["lean", *FLAGS, path], env=env, cwd=ROOT,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(result.stdout.replace(str(tmp) + os.sep, ""), end="", flush=True)
    if (result.returncode or "nonstandard=0" not in result.stdout or
            re.search("warning:|error:", result.stdout) or
            sum(result.stdout.count(p) for p in ("depends on axioms:", "does not depend on any axioms")) != len(headlines)):
        raise RuntimeError("incomplete kernel audit")


COMPONENTS = [
    "Bernstein.initial_polynomial", "Bernstein.radial_table", "Bernstein.angular_table",
    "D128.Basis.offsets_ok", "D128.Basis.decode_contractions",
    "Bernstein.bern_value_error", "Bernstein.fixed_error", "Bernstein.axis_error",
    "Bernstein.radial_eval", "Bernstein.angle_eval", "Bernstein.reciprocal_sine",
    "D128.exchange_of_certified_boxes", "D128.certified_of_tree", "D128.certified_of_remaining",
    "D128.Basis.AxisCheck.all_radial", "D128.Basis.AxisCheck.all_angular",
    "D128.Basis.AxisCheck.radial_sound", "D128.Basis.AxisCheck.angular_sound",
    "D128.Basis.AxisCheck.intermediate_bound", "D128.zip_index", "D128.cachedGrid_eq",
    "D128.Candidate.peel", "D128.Candidate.under_le", "D128.Candidate.positive_score",
    "D128.Candidate.formula", "D128.Candidate.realClear_floor",
    "D128.Candidate.compare_of_margin", "D128.Candidate.minorant_of_lower",
    "D128.Candidate.profile_sound", "D128.Candidate.plan_sound", "D128.Candidate.ready_all",
    "D128.all_certified_boxes", "D128.exchange",
    "D128.initial_sound", "D128.floorOn_le", "D128.coarse_bound", "D128.basic_sound",
    "D128.prepared_all", "D128.method_counts", "D128.certified_of_profiles", "D128.exchange_of_profiles",
    "Core.Bisect.split_sound", "Core.Bisect.floor_bound", "Bernstein.compare_constant",
    "Bernstein.packed_leaf", "Bernstein.packed_tree", "D128.certified_packed",
    "Core.Simple.simple_sound", "D128.simpleRows_ok", "D128.simple_count", "D128.simple_box",
    "D128.Basis.packedC_eq", "D128.Basis.precomputed", "D128.Basis.gridValues_eq",
    "Core.Contraction.padded_middle",
    "D128.moments_eq", "Core.cachedColumns_eq", "Core.window_eq",
    "Core.Rows.base_eq", "Core.Rows.split_eq", "Core.Rows.compareProfile_eq",
    "Core.Packed.split_eq", "Core.Packed.directRight_le",
    "Core.Contraction.middle_eq", "Core.Contraction.entry_eq",
    "D128.partition", "D128.counts", "Bernstein.tree_cover",
    "Bernstein.charts_of_partition", "Bernstein.checked_leaves",
    "Bernstein.kernel_upper", "D128.charts_of_roots", "D128.exchange_of_roots", "D128.F_x",
    "radial_residual", "angle_divisions", "matrix_floor", "Laguerre.row_shift",
    "D128.Ctab_eq", "D128.Ctab_bound", "D128.contraction_budget",
    "Laguerre.spectrum_digit", "Laguerre.series_eq_harmonic", "Laguerre.matrix_error",
    "Laguerre.contracted_charts", "D128.exchange_of_table_charts",
    "recurrence_bound", "angular_error", "D128.gram_verified", "D128.gram_exact", "D128.kernel_eq",
    "D128.exchange_of_series_charts", "Bernstein.table_nonneg", "Bernstein.split_left",
    "Bernstein.split_right", "Bernstein.linear_lower",
    "Bernstein.split_table", "Bernstein.base_le", "Bernstein.compare_le",
    "Core.store_error", "D128.shape", "D128.norm_eq", "D128.profile_ok",
    "Laguerre.orthogonal", "Laguerre.feature_norm", "Laguerre.G_bound",
    "Laguerre.gram_slice", "Laguerre.reduction", "gram_exchange",
    "Profile.knot_lower", "Profile.all_pairs", "Profile.g_integral",
    "D128.integral_xg", "D128.C_lt", "D128.spin_lt", "D128.Fx_lt", "D128.exchange_of_charts",
    "ExchangeBound.countableRank", "ExchangeBound.traceClass",
    "ExchangeBound.compact_operator", "ExchangeBound.unpolarized",
]
HEADLINES = [
    "D128.finiteRank_exchange", "D128.countable_extended_exchange",
    "D128.traceClass_exchange", "D128.compact_operator_exchange",
    "D128.unpolarized_exchange", "D128.enhancement_factor",
]


def scan(files):
    bad = re.compile(r"\b(sorry|admit|axiom|native_decide|ofReduceBool|trustCompiler|unsafe|implemented_by|extern|partial|sorryAx|csimp)\b")
    private = re.compile(r"/(?:home|mnt|Users|private|tmp|root)/")
    for path in [f for _, f in files.values()] + sorted(HERE.glob("*.py")):
        content = path.read_text()
        if private.search(content) or (path.suffix == ".lean" and bad.search(content)):
            raise SystemExit(f"source scan failed: {path.name}")
    for name, (_, path) in files.items():
        imports = re.findall(r"^import\s+([\w.]+)", path.read_text(), re.M)
        if name.startswith("Stage8Universal.Core.") and any(
                not m.startswith(("Init.", "Std.", "Stage8Universal.Core."))
                and m not in ("Init", "Std") for m in imports):
            raise SystemExit(f"non-core import in {name}")
        if any(m.startswith("Stage7CClosure.") and m != "Stage7CClosure.TraceClass" for m in imports):
            raise SystemExit(f"unexpected Stage 7C import in {name}")
    print(f"scan Lean={len(files)} forbidden=0 privacy=0", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packages", type=Path, nargs="?", default=None)
    parser.add_argument("-j", "--workers", type=int, choices=range(1, 33), default=8)
    args = parser.parse_args()
    if args.packages is None:
        args.packages = ROOT / ".lake/packages"
        if not args.packages.is_dir():
            common = subprocess.check_output(
                ["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
                cwd=ROOT, text=True).strip()
            args.packages = Path(common).parent / ".lake/packages"
    start = time.monotonic()
    with tempfile.TemporaryDirectory(dir=HERE, prefix=".stage8-universal-") as temp:
        tmp = Path(temp)
        env = environment(tmp, args.packages.resolve(strict=True))
        version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True, env=env)
        print(version.strip(), flush=True)
        if "version " + VERSION + "," not in version:
            raise SystemExit("unexpected Lean version")
        files = sources()
        new = {n: info for n, info in files.items() if n.startswith("Stage8Universal.")}
        closure = dependencies(files, new)
        scan(closure)
        peaks = build(tmp, env, closure, args.workers)
        print(f"peak_worker_KiB={max(peaks.values())} "
              f"peak_core_KiB={max(p for n, p in peaks.items() if '.Core.' in n)} "
              f"peak_analytic_KiB={max(p for n, p in peaks.items() if '.Analytic.' in n)}", flush=True)
        if any(rss > 2 * 1024**2 for n, rss in peaks.items() if ".Core." in n):
            raise SystemExit("Core worker exceeded 2 GiB")
        audit(tmp, env, sorted(new), COMPONENTS)
        print(f"components_verified wall_s={time.monotonic()-start:.2f}", flush=True)
        try:
            audit(tmp, env, ["Stage8Universal.Main"], HEADLINES)
        except RuntimeError as err:
            raise SystemExit(f"headline audit failed after {time.monotonic()-start:.2f}s: {err}") from err
        print(f"prerequisites={len(closure)-len(new)} stage8={len(new)} workers={args.workers} "
              f"wall_s={time.monotonic()-start:.2f} errors=0 warnings=0 nonstandard=0")


if __name__ == "__main__":
    main()
