"""v4 Morse8 verification driver.

Default (in-tree) mode emits and compiles the separation/Gram/fine covers and
the 45 in-tree projection coefficient groups.  ``--sample-orbit PATH`` emits
and compiles one archived orbit JSON (for example 7_0.json) as a semantic
exclusion shard.  ``--full-replay --archives DIR --clusters DIR`` is the full
archive replay entry point; ``--partial-m8-only`` explicitly allows the
M8-only partial replay (never silently green).
"""
import argparse
import concurrent.futures as cf
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from v4_common import PREFIX, gen_file, repo_root  # noqa: E402

LEAN = Path.home() / ".elan/bin/lean"
IMPORT_RE = re.compile(r"^public import (FormalChemResearch\.Morse8GlobalMin\.Generated\.[\w]+)", re.M)
BAD = re.compile(r"\b(sorry|admit|axiom|native_decide|ofReduceBool|unsafe|implemented_by|extern|partial|sorryAx|trustCompiler)\b")
STRICT_FLAGS = ["-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]


def lean_path():
    out = subprocess.check_output(["lake", "env", "bash", "-c", "echo $LEAN_PATH"],
                                  cwd=repo_root(), text=True).strip()
    return out


def setup_merged(tmp, scratch):
    lib = repo_root() / ".lake/build/lib/lean"
    merged = scratch / "merged"
    (merged / "FormalChemResearch").mkdir(parents=True, exist_ok=True)
    mg = merged / "FormalChemResearch/Morse8GlobalMin"
    mg.mkdir(parents=True, exist_ok=True)
    for entry in (lib / "FormalChemResearch").iterdir():
        if entry.name == "Morse8GlobalMin":
            for sub in entry.iterdir():
                dst = mg / sub.name
                if not dst.exists():
                    dst.symlink_to(sub)
        else:
            dst = merged / "FormalChemResearch" / entry.name
            if not dst.exists():
                dst.symlink_to(entry)
    gen = tmp / "FormalChemResearch/Morse8GlobalMin/Generated"
    gen.mkdir(parents=True, exist_ok=True)
    dst = mg / "Generated"
    if dst.exists() or dst.is_symlink():
        dst.unlink()
    dst.symlink_to(gen)
    return merged


def generated_modules(tmp):
    gen = tmp / "FormalChemResearch/Morse8GlobalMin/Generated"
    return [PREFIX + p.stem for p in sorted(gen.glob("*.lean"))]


def scan_forbidden(tmp, expected=None):
    gen = tmp / "FormalChemResearch/Morse8GlobalMin/Generated"
    files = sorted(gen.glob("*.lean"))
    if expected is not None:
        names = {m.removeprefix(PREFIX) for m in expected}
        files = [p for p in files if p.stem in names]
    if not files:
        raise SystemExit("forbidden-token scan: empty generated module list")
    for p in files:
        src = p.read_text()
        m = BAD.search(src)
        if m:
            raise SystemExit(f"forbidden source construct {m.group(0)!r} in {p}")
    print(f"scan generated_lean={len(files)} forbidden=0", flush=True)


def compile_all(tmp, jobs=8, expected=None):
    with tempfile.TemporaryDirectory(prefix="morse8-v4-compile-") as sdir:
        merged = setup_merged(tmp, Path(sdir))
        lp = lean_path()
        env = dict(os.environ, LEAN_PATH=f"{merged}:{lp}", LEAN_NUM_THREADS="1",
                   OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
        gen = tmp / "FormalChemResearch/Morse8GlobalMin/Generated"
        if expected is None:
            expected = generated_modules(tmp)
        expected = sorted(dict.fromkeys(expected))
        if not expected:
            raise SystemExit("compile_all: empty expected module list")
        missing = [m for m in expected if not (gen / (m.removeprefix(PREFIX) + ".lean")).is_file()]
        if missing:
            raise SystemExit(f"missing generated modules: {missing[:10]}")
        files = {m: gen / (m.removeprefix(PREFIX) + ".lean") for m in expected}
        deps = {}
        for name, p in files.items():
            text = p.read_text()
            deps[name] = {m for m in IMPORT_RE.findall(text) if m in files}
        pending, done = set(files), set()
        failures = []
        t0 = time.monotonic()

        def run(name):
            src = files[name]
            obj = merged / "FormalChemResearch/Morse8GlobalMin/Generated" / (src.stem + ".olean")
            cmd = [str(LEAN), *STRICT_FLAGS, "-R", str(tmp), "-o", str(obj), str(src)]
            begin = time.monotonic()
            proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
            return name, proc, time.monotonic() - begin

        with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
            running = {}
            while pending or running:
                ready = sorted((m for m in pending if deps[m] <= done), key=lambda m: (len(deps[m]), m))
                for m in ready[: jobs - len(running)]:
                    pending.remove(m)
                    running[pool.submit(run, m)] = m
                if not running:
                    failures.append(f"cyclic dependencies: {sorted(pending)}")
                    break
                for fut in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
                    name = running.pop(fut)
                    n, proc, wall = fut.result()
                    if proc.returncode != 0:
                        failures.append(f"{n} failed ({wall:.1f}s):\n{proc.stdout}{proc.stderr}")
                    else:
                        done.add(n)
                        print(f"built {n} wall_s={wall:.2f}", flush=True)
        if failures:
            print("\n".join(failures[:10]))
            raise SystemExit(f"{len(failures)} generated modules failed")
        if done != set(expected):
            raise SystemExit(f"compiled {len(done)} of {len(expected)} expected modules")
        print(f"generated modules built: {len(done)} wall_s={time.monotonic()-t0:.2f}", flush=True)
        return expected


def audit_generated(tmp, modules, jobs=1):
    """Compile one Lean audit that runs Lean.collectAxioms over every declaration."""
    modules = sorted(dict.fromkeys(modules))
    if not modules:
        raise SystemExit("axiom audit: empty module list")
    with tempfile.TemporaryDirectory(prefix="morse8-v4-audit-") as sdir:
        scratch = Path(sdir)
        merged = setup_merged(tmp, scratch)
        lp = lean_path()
        env = dict(os.environ, LEAN_PATH=f"{merged}:{lp}", LEAN_NUM_THREADS="1",
                   OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
        for m in modules:
            stem = m.removeprefix(PREFIX)
            if not (tmp / "FormalChemResearch/Morse8GlobalMin/Generated" / f"{stem}.lean").is_file():
                raise SystemExit(f"axiom audit: missing source for {m}")
            if not (merged / "FormalChemResearch/Morse8GlobalMin/Generated" / f"{stem}.olean").is_file():
                raise SystemExit(f"axiom audit: missing olean for {m}")
        # Non-module audit file: imported theorems remain thmInfo (in module mode
        # Lean 4.36 exposes imported theorems as axiomInfo to the meta layer).
        lines = ["import Lean"]
        lines += [f"import {m}" for m in modules]
        lines += ["", "open Lean Elab Command in", "run_cmd do"]
        lines += [
            "  let env ← getEnv",
            '  let mods := ("' + " ".join(modules) + '".splitOn " ").map String.toName',
            "  let allowed := [``propext, ``Classical.choice, ``Quot.sound]",
            "  let mut seen := NameSet.empty",
            "  let mut found := NameSet.empty",
            "  let mut count := 0",
            "  for mod in env.header.moduleNames, data in env.header.moduleData do",
            "    if mods.contains mod then",
            "      found := found.insert mod",
            "      if data.constNames.isEmpty then throwError \"empty module {mod}\"",
            "      for name in data.constNames do",
            "        let some ci := env.find? name | throwError \"missing declaration {name}\"",
            "        if name.toString.endsWith \"._unsafe_rec\" then throwError \"runtime auxiliary {name}\"",
            "        if let .defnInfo d := ci then",
            "          if d.safety == .partial then throwError \"partial declaration {name}\"",
            "        if ci.isUnsafe then throwError \"unsafe declaration {name}\"",
            "        match ci with",
            "        | .axiomInfo _ => throwError \"local axiom {name}\"",
            "        | _ => pure ()",
            "        count := count + 1",
            "        for dep in ← collectAxioms name do",
            "          unless allowed.contains dep do throwError \"nonstandard dependency {dep} in {name}\"",
            "          seen := seen.insert dep",
            "  for m in mods do",
            "    unless found.contains m do throwError \"missing module {m}\"",
            "  IO.println s!\"Lean.collectAxioms modules={mods.length} declarations={count} axioms={seen.toArray.qsort Name.lt} nonstandard=0 unsafe=0 runtime_auxiliaries=0\"",
        ]
        audit = scratch / "AuditGenerated.lean"
        audit.write_text("\n".join(lines) + "\n")
        obj = scratch / "AuditGenerated.olean"
        cmd = [str(LEAN), *STRICT_FLAGS, "-R", str(scratch), "-o", str(obj), str(audit)]
        proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
        out = proc.stdout + proc.stderr
        if proc.returncode != 0:
            raise SystemExit(f"generated axiom audit failed:\n{out}")
        m = re.search(r"Lean\.collectAxioms modules=(\d+) declarations=(\d+).*nonstandard=0 unsafe=0 runtime_auxiliaries=0", out)
        if not m:
            raise SystemExit(f"generated axiom audit missing summary:\n{out}")
        if int(m.group(1)) != len(modules) or int(m.group(2)) == 0:
            raise SystemExit(f"generated axiom audit bad counts: {m.group(0)} (expected {len(modules)} modules)")
        print(out.strip().splitlines()[-1], flush=True)
        return int(m.group(2))


def audit_theorem(tmp, module, theorem):
    """Compile #check/#print axioms for one generated theorem."""
    with tempfile.TemporaryDirectory(prefix="morse8-v4-thm-") as sdir:
        scratch = Path(sdir)
        merged = setup_merged(tmp, scratch)
        lp = lean_path()
        env = dict(os.environ, LEAN_PATH=f"{merged}:{lp}", LEAN_NUM_THREADS="1",
                   OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
        lines = ["module", "", f"public import {module}", "", "@[expose] public section", "",
                 f"#check {theorem}", f"#print axioms {theorem}"]
        audit = scratch / "TheoremAudit.lean"
        audit.write_text("\n".join(lines) + "\n")
        obj = scratch / "TheoremAudit.olean"
        cmd = [str(LEAN), *STRICT_FLAGS, "-R", str(scratch), "-o", str(obj), str(audit)]
        proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
        out = proc.stdout + proc.stderr
        if proc.returncode != 0:
            raise SystemExit(f"theorem audit failed for {theorem}:\n{out}")
        if theorem not in out:
            raise SystemExit(f"theorem audit missing {theorem}:\n{out}")
        if "depends on axioms" not in out and "does not depend on any axioms" not in out:
            raise SystemExit(f"theorem audit missing axioms line for {theorem}:\n{out}")
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        if "depends on axioms:" in out:
            tail = out.split("depends on axioms:", 1)[1].split("]", 1)[0]
            names = {x.strip(" [],\n") for x in tail.split(",") if x.strip(" [],\n")}
            if not names <= allowed:
                raise SystemExit(f"nonstandard axioms for {theorem}: {names}")
        print(out.strip(), flush=True)
        return out


def emit_in_tree(out):
    import separation_cover
    import projection_data
    shards = separation_cover.emit_cover(out) + projection_data.emit_projections(out)
    return shards


def emit_sample_orbit(out, path):
    import orbit_data
    group = orbit_data.load_single(path)
    return orbit_data.emit_group(out, group)


def expected_from_shards(shards):
    return [PREFIX + s["module"] for s in shards]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--sample-orbit", type=Path, default=None)
    ap.add_argument("--full-replay", action="store_true")
    ap.add_argument("--archives", type=Path, default=None)
    ap.add_argument("--clusters", type=Path, default=None)
    ap.add_argument("--partial-m8-only", action="store_true")
    args = ap.parse_args()
    if args.full_replay:
        if not args.archives:
            raise SystemExit("--full-replay requires --archives DIR")
        if args.clusters and args.partial_m8_only:
            raise SystemExit("--partial-m8-only cannot be combined with --clusters DIR")
        if not args.clusters and not args.partial_m8_only:
            raise SystemExit("--full-replay requires --clusters DIR (or explicit --partial-m8-only)")
        import full_replay
        full_replay.run(args.archives, args.out, args.jobs, args.clusters, args.partial_m8_only)
        return
    tmp = args.out or Path(tempfile.mkdtemp(prefix="morse8-v4-"))
    tmp.mkdir(parents=True, exist_ok=True)
    if args.sample_orbit:
        shards = emit_sample_orbit(tmp, args.sample_orbit)
    else:
        shards = emit_in_tree(tmp)
    expected = expected_from_shards(shards)
    print(f"emitted {len(shards)} shard descriptors under {tmp}", flush=True)
    scan_forbidden(tmp, expected)
    compile_all(tmp, args.jobs, expected)
    audit_generated(tmp, expected)


if __name__ == "__main__":
    main()
