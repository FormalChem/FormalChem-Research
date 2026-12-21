"""Clean, dependency-ordered kernel build of the Stage 8 D=512 development."""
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
ROOT = BASE.parents[2]
FLAGS = ["-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
VERSION = "4.36.0"
TARGET = "Stage8Universal.D512.Main"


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


def build(tmp, env, files, workers, work_dir=None):
    peaks, elapsed = {}, {}

    def obj_for(name):
        return tmp / (name.replace(".", "/") + ".olean")

    def read_rss(meter):
        if not meter.is_file():
            return None
        lines = [line.strip() for line in meter.read_text().splitlines() if line.strip()]
        if not lines:
            return None
        try:
            val = int(lines[-1])
        except ValueError:
            return None
        return val if val > 0 else None

    memo_fresh = {}

    def fresh(name):
        if name in memo_fresh:
            return memo_fresh[name]
        obj = obj_for(name)
        if not obj.is_file() or read_rss(obj.with_suffix(".rss")) is None:
            memo_fresh[name] = False
            return False
        stamp = obj.stat().st_mtime
        if files[name][1].stat().st_mtime > stamp:
            memo_fresh[name] = False
            return False
        ok = all(fresh(d) and obj_for(d).stat().st_mtime <= stamp for d in deps[name])
        memo_fresh[name] = ok
        return ok

    def compile_one(name):
        root, path = files[name]
        obj = obj_for(name)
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
    reused = 0
    if work_dir is not None:
        pending = {n for n in pending if not fresh(n)}
        done = set(files) - pending
        reused = len(done)
        for n in done:
            rss = read_rss(obj_for(n).with_suffix(".rss"))
            if rss is None:
                raise RuntimeError(f"missing or empty RSS measurement for {n}")
            peaks[n] = rss
        print(f"reused={reused} pending={len(pending)}", flush=True)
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
        (r"LeavesD512_\d+_\d+", 1248, "leaf_chunk", 1248),
        (r"ProfileD512_\d+_\d+", 135, "profile_chunk", 135),
        (r"SimpleD512_\d+", 96, "simple_chunk", 96),
        (r"GramD512_\d+", 1026, "gram_chunk", 1026),
        (r"Moments\d+", 440, "moment_chunk", 440),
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
    "D512.Bernstein.initial_polynomial", "D512.Bernstein.radial_table", "D512.Bernstein.angular_table",
    "D512.Basis.offsets_ok", "D512.Basis.decode_contractions",
    "D512.Bernstein.bern_value_error", "D512.Bernstein.fixed_error", "D512.Bernstein.axis_error",
    "D512.Bernstein.radial_eval", "D512.Bernstein.angle_eval", "D512.Bernstein.reciprocal_sine",
    "D512.exchange_of_certified_boxes", "D512.certified_of_tree", "D512.certified_of_remaining",
    "D512.Basis.AxisCheck.all_radial", "D512.Basis.AxisCheck.all_angular",
    "D512.Basis.AxisCheck.all_angular_mid",
    "D512.Basis.AxisCheck.radial_certificate", "D512.Basis.AxisCheck.angular_certificate",
    "D512.Basis.intermediate_bound", "D512.zip_index", "D512.cachedGrid_eq",
    "D512.Candidate.peel", "D512.Candidate.under_le", "D512.Candidate.positive_score",
    "D512.Candidate.formula", "D512.Candidate.realClear_floor",
    "D512.Candidate.compare_of_margin", "D512.Candidate.minorant_of_lower",
    "D512.Candidate.profile_sound", "D512.Candidate.plan_sound", "D512.Candidate.ready_all",
    "D512.all_certified_boxes", "D512.exchange",
    "D512.initial_sound", "D512.floorOn_le", "D512.coarse_bound", "D512.basic_sound",
    "D512.prepared_all", "D512.Candidate.method_counts", "D512.certified_of_profiles", "D512.exchange_of_profiles",
    "Core.Bisect.split_sound", "Core.Bisect.floor_bound", "Bernstein.compare_constant",
    "Bernstein.packed_leaf", "Bernstein.packed_tree", "D512.certified_packed",
    "D512.Simple.simple_sound", "D512.simpleRows_ok", "D512.simple_count", "D512.simple_box",
    "D512.Basis.packedC_eq", "D512.Basis.precomputed", "D512.Basis.gridValues_eq",
    "Core.Contraction.padded_middle",
    "D512.moments_eq_fast", "D512.moments_eq_momentsR", "Core.cachedColumns_eq", "Core.window_eq",
    "Core.Rows.base_eq", "Core.Rows.split_eq", "Core.Rows.compareProfile_eq",
    "Core.Contraction.middle_eq", "Core.Contraction.entry_eq",
    "D512.partition", "D512.counts", "Bernstein.tree_cover",
    "Bernstein.charts_of_partition", "Bernstein.checked_leaves",
    "Bernstein.kernel_upper", "D512.charts_of_roots", "D512.exchange_of_roots", "D512.F_x",
    "radial_residual", "angle_divisions", "matrix_floor", "Laguerre.row_shift",
    "D512.Ctab_eq_cached", "D512.Ctab_bound", "D512.contraction_budget",
    "Laguerre.spectrum_digit", "Laguerre.series_eq_harmonic", "Laguerre.matrix_error",
    "Laguerre.contracted_charts", "D512.exchange_of_table_charts",
    "recurrence_bound", "angular_error", "D512.gram_exact", "D512.kernel_eq",
    "D512.exchange_of_series_charts", "Bernstein.table_nonneg", "Bernstein.split_left",
    "Bernstein.split_right", "Bernstein.linear_lower",
    "Bernstein.split_table", "Bernstein.base_le", "Bernstein.compare_le",
    "Core.store_error", "D512.shape", "D512.norm_eq", "D512.profile_ok",
    "Laguerre.orthogonal", "Laguerre.feature_norm", "Laguerre.G_bound",
    "Laguerre.gram_slice", "Laguerre.reduction", "gram_exchange",
    "Profile.knot_lower", "Profile.all_pairs", "Profile.g_integral",
    "D512.integral_xg", "D512.C_lt", "D512.spin_lt", "D512.Fx_lt", "D512.exchange_of_charts",
    "ExchangeBound.countableRank", "ExchangeBound.traceClass",
    "ExchangeBound.compact_operator", "ExchangeBound.unpolarized",
    "D512.ctab_l1_eq", "D512.coefficientMass_eq", "D512.Basis.angular_hmL1",
    "D512.Basis.pre_l1_intermediate", "D512.tail_mass", "D512.objective_value",
]
HEADLINES = [
    "D512.finiteRank_exchange", "D512.countable_extended_exchange",
    "D512.traceClass_exchange", "D512.compact_operator_exchange",
    "D512.unpolarized_exchange", "D512.enhancement_factor",
    "D512.exchange", "D512.all_certified_boxes", "D512.profile",
    "D512.tail_mass", "D512.objective_value", "D512.C_pos",
    "D512.C_lt", "D512.spin_lt", "D512.Fx_lt",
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
        if name.startswith("Stage8Universal.D512.Core."):
            allowed_d512_core_extra = {
                "Stage8Universal.D512.Core.FastProof": {
                    "Mathlib.Data.Nat.Choose.Basic",
                    "Mathlib.Data.Nat.Factorial.Basic",
                    "Mathlib.Tactic.Ring",
                },
                "Stage8Universal.D512.Core.MomentCache": {"Lean"},
                "Stage8Universal.D512.Core.PackedBLink": {"Mathlib.Tactic.Ring"},
            }
            extra = allowed_d512_core_extra.get(name, set())
            if any(not m.startswith(("Init.", "Std.", "Stage8Universal.Core.", "Stage8Universal.D512.Core."))
                   and m not in ("Init", "Std") and m not in extra for m in imports):
                raise SystemExit(f"non-core import in {name}")
        if any(m.startswith("Stage7CClosure.") and m != "Stage7CClosure.TraceClass" for m in imports):
            raise SystemExit(f"unexpected Stage 7C import in {name}")
    print(f"scan Lean={len(files)} forbidden=0 privacy=0", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packages", type=Path, nargs="?", default=None)
    parser.add_argument("-j", "--workers", type=int, choices=range(1, 13), default=8)
    parser.add_argument("--work-dir", type=Path, default=None)
    args = parser.parse_args()
    if args.packages is None:
        args.packages = ROOT / ".lake/packages"
        if not args.packages.is_dir():
            common = subprocess.check_output(
                ["git", "rev-parse", "--path-format=absolute", "--git-common-dir"],
                cwd=ROOT, text=True).strip()
            args.packages = Path(common).parent / ".lake/packages"
    start = time.monotonic()
    if args.work_dir is not None:
        tmp = args.work_dir.resolve()
        tmp.mkdir(parents=True, exist_ok=True)
        args.work_dir = tmp
        run(tmp, args, start)
    else:
        with tempfile.TemporaryDirectory(dir=HERE, prefix=".stage8-universal-d512-") as temp:
            run(Path(temp), args, start)


def run(tmp, args, start):
    env = environment(tmp, args.packages.resolve(strict=True))
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True, env=env)
    print(version.strip(), flush=True)
    if "version " + VERSION + "," not in version:
        raise SystemExit("unexpected Lean version")
    files = sources()
    closure = dependencies(files, [TARGET])
    new = {n: info for n, info in closure.items() if n.startswith("Stage8Universal.")}
    scan(closure)
    peaks = build(tmp, env, closure, args.workers, args.work_dir)
    print(f"peak_worker_KiB={max(peaks.values())} "
          f"peak_core_KiB={max(p for n, p in peaks.items() if '.Core.' in n)} "
          f"peak_analytic_KiB={max(p for n, p in peaks.items() if '.Analytic.' in n)}", flush=True)
    if any(rss > 16 * 1024**2 for n, rss in peaks.items() if ".Core." in n):
        raise SystemExit("Core worker exceeded 16 GiB")
    audit(tmp, env, sorted(new), COMPONENTS)
    print(f"components_verified wall_s={time.monotonic()-start:.2f}", flush=True)
    try:
        audit(tmp, env, [TARGET], HEADLINES)
    except RuntimeError as err:
        raise SystemExit(f"headline audit failed after {time.monotonic()-start:.2f}s: {err}") from err
    print(f"prerequisites={len(closure)-len(new)} stage8={len(new)} workers={args.workers} "
          f"wall_s={time.monotonic()-start:.2f} errors=0 warnings=0 nonstandard=0")


if __name__ == "__main__":
    main()
