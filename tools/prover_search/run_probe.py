"""Entry point. --dry-check uses only CPU, temporary ledgers and read-only telemetry."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from uuid import uuid4

from . import gpu_guard, preflight, supervisor
from .budget_ledger import CAPS, Ledger
from .lean_verifier import Task, Verifier
from .sandbox import Sandbox, precheck

STAGES = ("warmup", "A", "B", "C")


def configs():
    # JSON is a YAML subset, usable without importing a GPU environment or PyYAML.
    result = {}
    for arm in "ABC":
        path = Path(__file__).parent / "configs" / f"probe_arm_{arm.lower()}.yaml"
        c = json.loads(path.read_text())
        if c["arm"] != arm or c["gpu_seconds"] != CAPS[arm]:
            raise ValueError("budget mismatch")
        result[arm] = c
    if result["B"]["warmup_gpu_seconds"] != CAPS["warmup"]:
        raise ValueError("warmup budget mismatch")
    result["warmup"] = dict(result["B"], arm="warmup", gpu_seconds=CAPS["warmup"],
                            fixed_seconds=0, samples=1, repair_rounds=0)
    return result


def supervisor_main():
    """Separate session. The gated orchestrator inherits the frozen job on stdin."""
    root, run_id, stage, devices = sys.argv[1:]
    root, config = Path(root), configs()[stage]
    output = root / "runs" / run_id / stage
    os.environ["HF_HOME"] = str(root.parent / "hf_cache")
    command = [sys.executable, "-m", "tools.prover_search.orchestrator", json.dumps(config), str(output)]
    with gpu_guard.acquire(root.parent / "gpu_locks", json.loads(devices)) as cards:
        ledger = Ledger(root.parent / "gpu_budget_ledger.json")
        row = supervisor.supervise(ledger, run_id, stage, cards, command)
        if row["status"] != "completed":
            raise RuntimeError(row["settlement_note"])
        progress = (output / "progress.jsonl").read_text().splitlines()
        outcomes = {r["lemma_id"]: r["status"] for r in map(json.loads, progress)}
        if stage == "warmup" and (len(outcomes) != 3 or
                                  any(s in {"not_run", "timeout", "guard_rejected"} for s in outcomes.values())):
            raise RuntimeError("incomplete calibration")
        if "not_run" not in outcomes.values():
            (output / "complete").write_text(row["attempt_id"])


def load_job(root):
    """Consume a separately approved, read-only CPU preflight and per-task snapshots."""
    report = root / "preflight_report.json"
    manifest = root / "benchmark_manifest_v1.json"
    if any(p.stat().st_mode & 0o222 for p in (report, manifest)):
        raise ValueError("expected read-only preflight and manifest")
    data = json.loads(report.read_text())
    if data["status"] != "passed":
        raise RuntimeError("preflight incomplete")
    items = json.loads(manifest.read_text())["items"]
    if not 18 <= len(items) <= 24 or len({t["lemma_id"] for t in items}) != len(items):
        raise ValueError("invalid frozen problem set")
    for stage, config in configs().items():
        if len(data["approved_uuids"][stage]) != config["gpus"]:
            raise ValueError("incorrect approved UUID count")
        if not re.fullmatch("[a-f0-9]{40}", data["revisions"][config["model"]]):
            raise ValueError("invalid revision")
    precheck(8)
    for item in items:
        if not re.fullmatch("[a-zA-Z0-9_.-]+", item["lemma_id"]):
            raise ValueError("invalid lemma id")
        task = Task(**item["task"])
        snap = Path(item["snapshot"]).resolve(strict=True)
        if not snap.is_relative_to(root) or not all(
                Path(p).resolve(strict=True).is_relative_to(snap) for p in item["libraries"]):
            raise ValueError("expected isolated snapshot and dependencies")
        box = Sandbox(snap, root / "build-slots", item["libraries"])
        box.check()
        if task.signature:
            Verifier(box, task).verify(task.reference)
    return data, items


def launch(root, resume):
    data, items = load_job(root)
    run_id = resume or uuid4().hex
    if not re.fullmatch("[a-f0-9]{32}", run_id):
        raise ValueError("invalid run ID")
    folder = root / "runs" / run_id
    if resume and not folder.is_dir():
        raise ValueError("unknown run ID")
    print("run_id", run_id, flush=True)
    for stage in STAGES:
        if (folder / stage / "complete").is_file():
            continue
        uuids = json.dumps(data["approved_uuids"][stage])
        job = dict(revisions=data["revisions"], items=items[:3] if stage == "warmup" else items)
        subprocess.run([sys.executable, "-c",
                        "from tools.prover_search.run_probe import supervisor_main; supervisor_main()",
                        str(root), run_id, stage, uuids], start_new_session=True, check=True,
                       input=json.dumps(job).encode())


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--dry-check", action="store_true")
    mode.add_argument("--launch-approved", type=Path, metavar="PROVER_PROBES")
    parser.add_argument("--resume")
    args = parser.parse_args()
    if args.dry_check:
        if args.resume:
            parser.error("--resume requires --launch-approved")
        os.environ["CUDA_VISIBLE_DEVICES"] = ""
        print("gpu_seconds", {stage: configs()[stage]["gpu_seconds"] for stage in STAGES})
        preflight.dry_check(configs()["A"])
        for card in gpu_guard.inventory().values():
            print(card.index, card.uuid, "compute", len(card.compute), "MiB", card.used,
                  "utilization", card.utilization, "idle", card.idle)
        print(gpu_guard.smi("topo", "-m"))
        print("CPU checks passed. GPU inference not_run.")
    else:
        launch(args.launch_approved.resolve(strict=True), args.resume)


if __name__ == "__main__":
    main()
