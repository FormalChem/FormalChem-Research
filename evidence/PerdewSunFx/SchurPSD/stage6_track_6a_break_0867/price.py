"""Offline only. Run from here with the frozen probe and Stage 5 search inputs present."""
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS"):
    os.environ[name] = "2"
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
import numpy as np

PROBE = Path("../stage6_probe_6a0_break_0867")
SEED = PROBE / ".work/blend"
WORK = Path(".work/blend")


def main():
    start = time.monotonic()
    last = json.loads((SEED / "pricing.log").read_text())[-1]
    with np.load(SEED / "priced.npz") as data:
        dims = [data[f"W{i}"].shape[1] for i in range(4)]
        if (last["step"] != 365 or int(data["step"]) != 365 or
                last["C"] != 1.0922797765312664 or int(data["order"]) != 6 or
                dims != [26, 31, 14, 36] or last["slowest_contact"] != -1/262144 or
                not np.array_equal(data["omega"], np.arange(385)/8)):
            raise ValueError("unexpected training seed")
    WORK.mkdir(parents=True, exist_ok=False)
    # The probe writes checkpoints only to argv[3]. Its lazy grid uses a
    # three-dimensional real PSD cone with Nesterov–Todd scaling.
    args = [sys.executable, "-B", PROBE / "price.py", "445", SEED, WORK, "3", "lazy"]
    # Limit wall time and aggregate process CPU time. Request the probe's
    # checkpoint-preserving stop before the hard cap, allowing one last step.
    ticks = os.sysconf("SC_CLK_TCK")
    with subprocess.Popen(args) as proc:
        stat = Path(f"/proc/{proc.pid}/stat")
        while proc.poll() is None:
            try:
                fields = stat.read_text().split()
            except FileNotFoundError:
                break
            cpu = (int(fields[13])+int(fields[14]))/ticks
            elapsed = time.monotonic()-start
            if max(cpu,elapsed) >= 1160:
                (WORK/"stop").touch(exist_ok=True)
            if max(cpu,elapsed) >= 1190:
                proc.terminate()
                proc.wait()
                break
            try:
                proc.wait(timeout=1)
            except subprocess.TimeoutExpired:
                pass
        else:
            if proc.returncode:
                raise subprocess.CalledProcessError(proc.returncode,args)
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    log = json.loads((WORK / "pricing.log").read_text())
    with np.load(WORK / "priced.npz") as data:
        if int(data["step"]) != log[-1]["step"]:
            raise ValueError("interrupted snapshot")
    curve = dict(seed=last, continuation=log, wall_seconds=time.monotonic()-start,
                 cpu_seconds=usage.ru_utime+usage.ru_stime)
    (WORK / "trajectory.json").write_text(json.dumps(curve, allow_nan=False, indent=2)+"\n")


if __name__ == "__main__":
    main()
