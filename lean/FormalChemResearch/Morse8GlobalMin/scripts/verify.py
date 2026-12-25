"""v4 Morse8 verification driver.

Default (in-tree) mode emits and compiles the separation/Gram/fine covers and
the 18 in-tree projection coefficient groups.  ``--sample-orbit PATH`` emits
and compiles one archived orbit JSON (for example 7_0.json) as a semantic
exclusion shard.  ``--full-replay --archives DIR`` is the full archive replay
entry point (see full_replay.py).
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


def lean_path():
    out = subprocess.check_output(["lake", "env", "bash", "-c", "echo $LEAN_PATH"],
                                  cwd=repo_root(), text=True).strip()
    return out


def setup_merged(tmp):
    lib = repo_root() / ".lake/build/lib/lean"
    merged = tmp / "merged"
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
    mods = []
    for p in sorted(gen.glob("*.lean")):
        mods.append(PREFIX + p.stem)
    return mods


def compile_all(tmp, jobs=8):
    merged = setup_merged(tmp)
    lp = lean_path()
    env = dict(os.environ, LEAN_PATH=f"{merged}:{lp}", LEAN_NUM_THREADS="1",
               OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    gen = tmp / "FormalChemResearch/Morse8GlobalMin/Generated"
    files = {PREFIX + p.stem: p for p in sorted(gen.glob("*.lean"))}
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
        cmd = [str(LEAN), "-R", str(tmp), "-o", str(obj), str(src)]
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
    print(f"generated modules built: {len(done)} wall_s={time.monotonic()-t0:.2f}", flush=True)


def emit_in_tree(out):
    import separation_cover
    import projection_data
    shards = separation_cover.emit_cover(out) + projection_data.emit_projections(out)
    return shards


def emit_sample_orbit(out, path):
    import orbit_data
    group = orbit_data.load_single(path)
    return orbit_data.emit_group(out, group)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--sample-orbit", type=Path, default=None)
    ap.add_argument("--full-replay", action="store_true")
    ap.add_argument("--archives", type=Path, default=None)
    ap.add_argument("--clusters", type=Path, default=None)
    args = ap.parse_args()
    if args.full_replay:
        if not args.archives:
            raise SystemExit("--full-replay requires --archives DIR")
        import full_replay
        full_replay.run(args.archives, args.out, args.jobs, args.clusters)
        return
    tmp = args.out or Path(tempfile.mkdtemp(prefix="morse8-v4-"))
    tmp.mkdir(parents=True, exist_ok=True)
    if args.sample_orbit:
        shards = emit_sample_orbit(tmp, args.sample_orbit)
    else:
        shards = emit_in_tree(tmp)
    print(f"emitted {len(shards)} shard descriptors under {tmp}", flush=True)
    compile_all(tmp, args.jobs)


if __name__ == "__main__":
    main()
