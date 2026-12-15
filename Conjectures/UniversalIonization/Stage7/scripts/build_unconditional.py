"""Build Unconditional modules, selected modules, or the full production suite with --all."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
import shutil
import subprocess
from time import monotonic

from audit_all_w4 import BUILD, ENV, FORBIDDEN, IMPORT, LEAN, ROOT, workspace

PREFIX = "W4Ionization.Unconditional."
ALLOWED = {"RealHamiltonian", "HeliumDianion", "HeliumSharp", "LithiumDianion",
           "SecondPeriod", "Universal", "Unconditional"}


def output(name):
    return BUILD.joinpath(*name.split(".")).with_suffix(".olean")


def seed(parent):
    """Copy a built checkout into a fresh worktree, in build timestamp order."""
    parent = parent.resolve()
    objects = sorted((parent / "W4Ionization").rglob("*.olean"),
                     key=lambda p: p.stat().st_mtime_ns)
    if not objects or parent.resolve() == BUILD.resolve():
        raise SystemExit(f"Expected a separate built W4 library at {parent}")
    parent_root = parent.parents[len(BUILD.relative_to(ROOT).parts) - 1]
    parent_lean = parent_root / LEAN.relative_to(ROOT)
    for obj in objects:
        rel = obj.relative_to(parent)
        dest = BUILD / rel
        if dest.exists():
            continue
        source = rel.with_suffix(".lean")
        parent_src, local_src = parent_lean / source, LEAN / source
        if not parent_src.is_file() or not local_src.is_file():
            raise SystemExit(f"Cannot seed missing source: {source}")
        if parent_src.read_bytes() != local_src.read_bytes():
            raise SystemExit(f"Cannot seed changed source: {source}")
        dest.parent.mkdir(parents=True, exist_ok=True)
        # Give copies fresh timestamps after checkout, preserving dependency order.
        shutil.copyfile(obj, dest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="build all 485 production modules")
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=1)
    parser.add_argument("--seed-build", type=Path, metavar="PARENT_BUILD")
    parser.add_argument("modules", nargs="*", help="short or fully qualified module names")
    args = parser.parse_args()
    cwd = workspace()
    if args.seed_build:
        seed(args.seed_build)
    if args.all and args.modules:
        parser.error("--all cannot be combined with module names")
    source_root = LEAN if args.all else LEAN / "W4Ionization/Unconditional"
    sources = {".".join(p.relative_to(LEAN).with_suffix("").parts): p
               for p in sorted(source_root.rglob("*.lean"))}
    selected = {m if m.startswith(PREFIX) else PREFIX + m for m in args.modules} or set(sources)
    if missing := selected - sources.keys():
        raise SystemExit(f"Unknown modules: {sorted(missing)}")
    imports = {}
    for name in sorted(selected):
        body = sources[name].read_text()
        if hit := FORBIDDEN.search(body):
            raise SystemExit(f"{name}: forbidden {hit[0]} at offset {hit.start()}")
        imports[name] = IMPORT.findall(body)
        for dep in imports[name]:
            if not args.all and dep.split(".")[1] not in ALLOWED:
                raise SystemExit(f"{name}: disallowed import {dep}")
    order = TopologicalSorter({m: selected.intersection(ds) for m, ds in imports.items()})
    order.prepare()
    env = dict(ENV, LEAN_NUM_THREADS="1", LAKE_JOBS="1")
    env["LEAN_PATH"] = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=cwd, env=env, text=True).strip()

    def build(name):
        dest = output(name)
        for dep in imports[name]:
            if not output(dep).is_file() or not output(dep).stat().st_size:
                raise SystemExit(f"{name}: build or seed {dep} first")
        if (dest.is_file() and dest.stat().st_size
                and dest.stat().st_mtime_ns > sources[name].stat().st_mtime_ns
                and all(dest.stat().st_mtime_ns >= output(d).stat().st_mtime_ns
                        for d in imports[name])):
            print(f"{name} up to date", flush=True)
            return
        dest.parent.mkdir(parents=True, exist_ok=True)
        start = monotonic()
        subprocess.run(["lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                        f"--root={ROOT}", "-o", dest, sources[name]], cwd=cwd, env=env, check=True)
        print(f"{name} compiled in {monotonic() - start:.2f}s", flush=True)

    with ThreadPoolExecutor(args.jobs) as pool:
        running = {}
        while order.is_active():
            for name in order.get_ready():
                running[pool.submit(build, name)] = name
            for finished in wait(running, return_when=FIRST_COMPLETED).done:
                finished.result()
                order.done(running.pop(finished))


if __name__ == "__main__":
    main()
