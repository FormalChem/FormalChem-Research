"""v4 full-replay entry point for the archived Morse8 certificate set.

This ports the legacy archive generator flow onto the v4 Full layer and v4
generated module names.  The 10.7 GB Zenodo archive (doi:10.5281/zenodo.25580820)
is an external input; the default in-tree verification does not require it.
"""
import argparse
import os
import tempfile
from pathlib import Path

import cluster_charts
import generate_shards
import projection_data
import separation_cover
import seven_shards
from v4_common import finalize_lean, gen_file, repo_root


def move_flat(out: Path):
    gen = out / "FormalChemResearch/Morse8GlobalMin/Generated"
    gen.mkdir(parents=True, exist_ok=True)
    for p in sorted(out.glob("*.lean")):
        text = finalize_lean(p.read_text())
        (gen / p.name).write_text(text)
        p.unlink()


def run(archives: Path, out: Path | None = None, jobs: int = 8, clusters: Path | None = None):
    archives = Path(archives)
    if (archives / "orbits").is_dir():
        os.environ.setdefault("MORSE8_ORBITS_DIR", str(archives / "orbits"))
    tmp = out or Path(tempfile.mkdtemp(prefix="morse8-v4-full-"))
    tmp.mkdir(parents=True, exist_ok=True)
    shards = separation_cover.emit_cover(tmp)
    shards += projection_data.emit_projections(tmp)
    report = generate_shards.generate(archives, tmp, min(jobs, 12))
    shards += report["shards"]
    if clusters is not None:
        shards += cluster_charts.emit_charts(clusters, tmp)
        shards += seven_shards.emit_seven(clusters, tmp)
        shards.append(seven_shards.joint_result(tmp, report.get("high_degree", [])))
    move_flat(tmp)
    print(f"full replay generated {len(shards)} shard descriptors under {tmp}", flush=True)
    # Compile generated modules through the same v4 driver.
    import verify
    verify.compile_all(tmp, jobs)
    return tmp
