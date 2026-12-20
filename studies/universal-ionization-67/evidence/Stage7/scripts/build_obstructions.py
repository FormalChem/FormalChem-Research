"""Compile the W4 obstruction modules and optionally verify their public theorems."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import time


TRACK = Path(__file__).resolve().parents[1]
ROOT = TRACK.parents[3]
SOURCE = ROOT / "lean/Conjectures/UniversalIonization/Stage7/lean"
OUTPUT = TRACK / ".build"
NAMESPACE = "W4Ionization.Obstructions"
MODULES = (
    "DianionGeometryObstructions",
    "VariationalBarrierTheorems",
    "CoreOuterNecessary",
    "NonPowerWeightReduction",
)


def lake_root():
    cache = Path(".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean")
    if (ROOT / cache).is_file() or not (ROOT / ".git").is_file():
        return ROOT
    # A fresh worktree can use the compiled packages without modifying its Lake config.
    gitdir = (ROOT / ".git").read_text().removeprefix("gitdir: ").strip()
    metadata = ROOT / gitdir
    shared = (metadata / (metadata / "commondir").read_text().strip()).resolve().parent
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        if (ROOT / name).read_bytes() != (shared / name).read_bytes():
            raise RuntimeError(f"incompatible shared Lake environment: {name}")
    if not (shared / cache).is_file():
        raise RuntimeError("compiled Mathlib cache unavailable")
    return shared


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--module", choices=MODULES)
    args = parser.parse_args()
    cwd = lake_root()
    env = dict(os.environ, CRNT_LEAN_THREADS="2",
               CRNT_LAKE_JOBS="1", PYTHONDONTWRITEBYTECODE="1")
    env.setdefault("CRNT_BUILD_SLOTS", "8")
    env["PATH"] = str(Path.home() / ".elan/bin") + os.pathsep + env["PATH"]
    lake_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                        cwd=cwd, env=env, text=True).strip()
    env["LEAN_PATH"] = lake_path + os.pathsep + str(OUTPUT)
    for module in (args.module,) if args.module else MODULES:
        relative = Path(*NAMESPACE.split(".")) / module
        source = (SOURCE / relative).with_suffix(".lean")
        dest = (OUTPUT / relative).with_suffix(".olean")
        code = source.read_text()
        if re.search(r"\b(sorry|admit|axiom|native_decide|ofReduceBool)\b", code):
            raise ValueError(f"forbidden token in {source}")
        dest.parent.mkdir(parents=True, exist_ok=True)
        start = time.monotonic()
        subprocess.run([ROOT / "scripts/build_queue.sh", "lake", "env", "lean",
                        "-DwarningAsError=true", f"--root={SOURCE}", "-o", dest, source],
                       cwd=cwd, env=env, check=True)
        print(f"{module} compiled in {time.monotonic() - start:.2f}s", flush=True)
        if args.audit:
            names = re.findall(r"^(?:theorem|lemma)\s+(\w+)", code, re.MULTILINE)
            subprocess.run([ROOT / "scripts/verify_axioms.sh", f"{NAMESPACE}.{module}",
                            *(f"{NAMESPACE}.{name}" for name in names)],
                           cwd=cwd, env=env, check=True)


if __name__ == "__main__":
    main()
