"""Compile the W4 universal modules and optionally audit their public theorems."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import time


BASE = Path(__file__).resolve().parents[1]
ROOT = BASE.parents[3]
LEAN = ROOT / "lean/Conjectures/UniversalIonization/Stage7/lean"
BUILD = BASE / ".build"
PREFIX = "W4Ionization.Universal"
MODULES = ("IntervalArith", "ResidualArith", "WaveGrid", "ThreeChannelSOS", "ThreeChannelEnergy",
           "CoulombVariation", "SphereProjection", "AngularMoments", "LegendreSphere", "CoulombLower",
           "CertS40", "CertS43Base", "CertS43Part1", "CertS43Part2", "CertS43Part3", "CertS43Part4",
           "CertS43", "VariationalCeiling", "PolarShell", "VariationalBridge", "HPSAlgebraS4")


# Explicit requests for physical lower bounds must survive a partial implementation.
PHYSICAL_LOWER_BOUNDS = {"CertS40": "beta3D_s40_ge", "CertS43": "beta3D_s43_ge"}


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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--only", nargs="+", choices=MODULES)
    args = parser.parse_args()
    workspace = lake_workspace()
    env = dict(os.environ, CRNT_BUILD_SLOTS="8", CRNT_LEAN_THREADS="2", CRNT_LAKE_JOBS="1")
    env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env["PATH"]
    base_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                        cwd=workspace, env=env, text=True).strip()
    env["LEAN_PATH"] = base_path + os.pathsep + str(BUILD)
    folder = Path(*PREFIX.split("."))
    (BUILD / folder).mkdir(parents=True, exist_ok=True)
    missing = []
    for mod in args.only or MODULES:
        source = LEAN / folder / (mod + ".lean")
        content = source.read_text()
        banned = re.search(r"\b(sorry|admit|axiom|native_decide|ofReduceBool)\b", content)
        if banned:
            raise SystemExit(f"{source}: forbidden token {banned[0]}")
        started = time.monotonic()
        subprocess.run([ROOT / "scripts/build_queue.sh", "lake", "env", "lean",
                        "-DwarningAsError=true", f"--root={LEAN}", "-o",
                        BUILD / folder / (mod + ".olean"), source],
                       cwd=workspace, env=env, check=True)
        print(f"{mod} compiled in {time.monotonic()-started:.2f}s (includes queue)", flush=True)
        if args.audit:
            names = re.findall(r"^(?:theorem|lemma)\s+([\w.']+)", content, re.MULTILINE)
            required = PHYSICAL_LOWER_BOUNDS.get(mod)
            if required and required not in names:
                missing.append(f"{PREFIX}.{required}")
            subprocess.run([ROOT / "scripts/verify_axioms.sh", f"{PREFIX}.{mod}",
                            *(f"{PREFIX}.{name}" for name in names)],
                           cwd=workspace, env=env, check=True)

    if missing:
        raise SystemExit("Missing required physical theorem(s): " + ", ".join(missing))


if __name__ == "__main__":
    main()
