"""v4 full-replay entry point for the archived Morse8 certificate set.

The 10.7 GB Zenodo archive (doi:10.5281/zenodo.25580820) is an external input.
``--full-replay`` requires both ``--archives`` and ``--clusters``; the explicit
``--partial-m8-only`` mode is reported as partial and never claims
``unique_unconditional``.
"""
import os
import tempfile
from pathlib import Path

import cluster_charts
import generate_shards
import projection_data
import separation_cover
import seven_shards
from v4_common import PREFIX, finalize_lean


def run(archives: Path, out: Path | None = None, jobs: int = 8,
        clusters: Path | None = None, partial_m8_only: bool = False):
    archives = Path(archives)
    if clusters is not None and partial_m8_only:
        raise SystemExit("full replay cannot combine --clusters and --partial-m8-only")
    if clusters is None and not partial_m8_only:
        raise SystemExit("full replay requires --clusters (or explicit --partial-m8-only)")
    if (archives / "orbits").is_dir():
        os.environ.setdefault("MORSE8_ORBITS_DIR", str(archives / "orbits"))
    tmp = out or Path(tempfile.mkdtemp(prefix="morse8-v4-full-"))
    tmp.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="morse8-v4-raw-") as raw_str:
        raw = Path(raw_str)
        shards = separation_cover.emit_cover(raw)
        shards += projection_data.emit_projections(raw)
        report = generate_shards.generate(archives, raw, min(jobs, 12))
        shards += report["shards"]
        if clusters is not None:
            shards += cluster_charts.emit_charts(clusters, raw)
            shards += seven_shards.emit_seven(clusters, raw)
            shards.append(seven_shards.joint_result(raw, report.get("high_degree", [])))
        # Exact manifest: only files created in the fresh temporary raw tree.
        raw_files = sorted(raw.rglob("*.lean"))
        if not raw_files:
            raise SystemExit("full replay produced no Lean shards")
        stems = [p.stem for p in raw_files]
        if len(stems) != len(set(stems)):
            raise SystemExit("full replay produced duplicate module stems")
        gen = tmp / "FormalChemResearch/Morse8GlobalMin/Generated"
        gen.mkdir(parents=True, exist_ok=True)
        manifest = []
        for p in raw_files:
            text = finalize_lean(p.read_text())
            (gen / p.name).write_text(text)
            manifest.append(PREFIX + p.stem)
        manifest = sorted(manifest)
        shard_modules = {PREFIX + s["module"] for s in shards}
        missing = sorted(shard_modules - set(manifest))
        if missing:
            raise SystemExit(f"shard descriptors missing generated files: {missing[:10]}")
        print(f"full replay generated {len(manifest)} modules ({len(shards)} descriptors) under {tmp}", flush=True)
    import verify
    status = "partial" if clusters is None else "complete"
    print(f"full replay status={status}", flush=True)
    verify.scan_forbidden(tmp, manifest)
    verify.compile_all(tmp, jobs, manifest)
    verify.audit_generated(tmp, manifest)
    if clusters is not None:
        if "FormalChemResearch.Morse8GlobalMin.Generated.CombinedResult" not in manifest:
            raise SystemExit("complete full replay missing CombinedResult")
        verify.audit_theorem(tmp, "FormalChemResearch.Morse8GlobalMin.Generated.CombinedResult",
                             "Morse8.unique_unconditional")
    else:
        print("partial M8-only replay: unique_unconditional not assembled", flush=True)
    return tmp
