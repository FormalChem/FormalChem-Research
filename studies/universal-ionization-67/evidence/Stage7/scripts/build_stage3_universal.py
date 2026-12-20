"""Compile the Stage 3 universal modules (WP-5) and optionally audit axioms.

Modules are built in dependency stages; every module inside one stage is
independent of the others and may run concurrently, while the stage barriers
keep dependants from starting before their imports exist.  The four
``CertS445Part1..4`` sources depend only on ``CertS445Base`` and are therefore
built in parallel. Use --incremental to reuse outputs newer than their
source and direct imports. --only assumes unselected imports are already built.

The script never overrides an externally supplied ``CRNT_BUILD_SLOTS`` /
``CRNT_LEAN_THREADS`` / ``CRNT_LAKE_JOBS``; it only fills in the defaults
``8 / 2 / 1`` when those variables are absent.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

BASE = Path(__file__).resolve().parents[1]
ROOT = BASE.parents[3]
LEAN = ROOT / "lean/Conjectures/UniversalIonization/Stage7/lean"
BUILD = BASE / ".build"

# Dependency stages, in build order.  Each stage is a list of (source relative
# path, dotted module name) entries that are mutually independent.
STAGES = [
    [
        ("W4Ionization/Universal/HPSAlgebraS445.lean",
         "W4Ionization.Universal.HPSAlgebraS445"),
        ("W4Ionization/Universal/FourChannelEnergy.lean",
         "W4Ionization.Universal.FourChannelEnergy"),
    ],
    [
        ("W4Ionization/Universal/FourChannelArith.lean",
         "W4Ionization.Universal.FourChannelArith"),
    ],
    [
        ("W4Ionization/Universal/FourChannelLower.lean",
         "W4Ionization.Universal.FourChannelLower"),
        ("W4Ionization/Universal/CertS445Base.lean",
         "W4Ionization.Universal.CertS445Base"),
    ],
    [
        ("W4Ionization/Universal/CertS445Part1.lean",
         "W4Ionization.Universal.CertS445Part1"),
        ("W4Ionization/Universal/CertS445Part2.lean",
         "W4Ionization.Universal.CertS445Part2"),
        ("W4Ionization/Universal/CertS445Part3.lean",
         "W4Ionization.Universal.CertS445Part3"),
        ("W4Ionization/Universal/CertS445Part4.lean",
         "W4Ionization.Universal.CertS445Part4"),
    ],
    [
        ("W4Ionization/Universal/CertS445.lean",
         "W4Ionization.Universal.CertS445"),
    ],
]

MODULES = [entry for stage in STAGES for entry in stage]

# Physical record theorem(s) that must survive an audit of each module.
REQUIRED = {
    "W4Ionization.Universal.CertS445": [
        "beta3D_s445_ge",
        "beta3D_s445_ge_ennreal",
        "fermion_ionization_s445_Z1_of_beta3D",
    ],
    "W4Ionization.Universal.HPSAlgebraS445": ["fermion_ionization_s445_Z1"],
}


def lake_workspace():
    candidates = [ROOT]
    pointer = ROOT / ".git"
    if pointer.is_file():
        git_dir = (ROOT / pointer.read_text().strip().removeprefix("gitdir: ")).resolve()
        common = git_dir / "commondir"
        if common.is_file():
            candidates.append((git_dir / common.read_text().strip()).resolve().parent)
    for path in candidates:
        if (path / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
            if all((path / name).read_bytes() == (ROOT / name).read_bytes()
                   for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")):
                return path
    raise SystemExit("Missing a built Mathlib for the pinned Lake workspace")


def declared_names(source):
    """Theorem and lemma names declared at the top level of a module."""
    return re.findall(r"^(?:theorem|lemma)\s+([\w.']+)",
                      source.read_text(encoding="utf-8"), re.MULTILINE)


def build_one(rel, mod, workspace, env, incremental):
    source = LEAN / rel
    content = source.read_text(encoding="utf-8")
    banned = re.search(r"\b(sorry|admit|axiom|native_decide|ofReduceBool)\b", content)
    if banned:
        raise SystemExit(f"{source}: forbidden token {banned[0]}")
    folder = BUILD / Path(*mod.split(".")[:-1])
    folder.mkdir(parents=True, exist_ok=True)
    obj = folder / (mod.rsplit(".", 1)[-1] + ".olean")
    if incremental and obj.is_file():
        imports = re.findall(r"^import (W4Ionization[.\w]+)", content, re.MULTILINE)
        inputs = [source, *(BUILD / Path(*name.split(".")).with_suffix(".olean")
                            for name in imports)]
        if all(path.is_file() and path.stat().st_mtime_ns < obj.stat().st_mtime_ns
               for path in inputs):
            print(f"{mod} up to date", flush=True)
            return None
    started = time.monotonic()
    subprocess.run([ROOT / "scripts/build_queue.sh", "lake", "env", "lean",
                    "-DwarningAsError=true", f"--root={LEAN}", "-o", obj, source],
                   cwd=workspace, env=env, check=True)
    elapsed = time.monotonic() - started
    print(f"{mod} compiled in {elapsed:.2f}s (includes queue)", flush=True)
    return elapsed


def audit_one(rel, mod, workspace, env):
    names = declared_names(LEAN / rel)
    if not names:
        raise SystemExit(f"{mod}: no public theorems or lemmas found")
    namespace = mod.rsplit(".", 1)[0]
    if mod.endswith(".FourChannelArith"):
        namespace += ".FourChannel"
    required = REQUIRED.get(mod, [])
    missing = [name for name in required if name not in names]
    if missing:
        raise SystemExit("Missing required physical theorem(s): "
                         + ", ".join(f"{namespace}.{name}" for name in missing))
    subprocess.run([ROOT / "scripts/verify_axioms.sh", mod,
                    *(f"{namespace}.{name}" for name in names)],
                   cwd=workspace, env=env, check=True)
    return len(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--incremental", action="store_true")
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--only", nargs="+", choices=[m for _, m in MODULES])
    args = parser.parse_args()
    workspace = lake_workspace()
    env = dict(os.environ)
    env.setdefault("CRNT_BUILD_SLOTS", "8")
    env.setdefault("CRNT_LEAN_THREADS", "2")
    env.setdefault("CRNT_LAKE_JOBS", "1")
    env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env["PATH"]
    base_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                        cwd=workspace, env=env, text=True).strip()
    env["LEAN_PATH"] = base_path + os.pathsep + str(BUILD)
    slots = int(env["CRNT_BUILD_SLOTS"])

    selected = []
    for stage in STAGES:
        wanted = [entry for entry in stage if not args.only or entry[1] in args.only]
        if wanted:
            selected.append(wanted)

    timings = {}
    for stage in selected:
        workers = min(len(stage), slots)
        with ThreadPoolExecutor(max_workers=workers) as pool:
            futures = [pool.submit(build_one, rel, mod, workspace, env, args.incremental)
                       for rel, mod in stage]
            for (rel, mod), future in zip(stage, futures):
                elapsed = future.result()
                if elapsed is not None:
                    timings[mod] = elapsed

    audited = 0
    if args.audit:
        with ThreadPoolExecutor(max_workers=min(4, slots)) as pool:
            futures = [pool.submit(audit_one, rel, mod, workspace, env)
                       for stage in selected for rel, mod in stage]
            audited = sum(future.result() for future in futures)

    print("\n=== Stage 3 universal build summary ===", flush=True)
    for mod in timings:
        print(f"{mod}: {timings[mod]:.2f}s", flush=True)
    print(f"total compiled: {len(timings)} module(s)", flush=True)
    if args.audit:
        print(f"verified public declarations: {audited}", flush=True)
    else:
        print("audit skipped (pass --audit to verify axioms)", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
