"""Time unmodified Stage 3 sources using the pinned local toolchain and read-only imports."""
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]
ROOT = BASE.parents[2]
LEAN = BASE / "lean"
UNIV = LEAN / "W4Ionization/Universal"


def main():
    env = dict(os.environ, LC_ALL="C", CRNT_BUILD_SLOTS="8", CRNT_LEAN_THREADS="2",
               CRNT_LAKE_JOBS="1", PYTHONDONTWRITEBYTECODE="1")
    import sys
    sys.path.insert(0, str(BASE / "scripts"))
    from build_stage3_universal import lake_workspace
    packages = sorted((lake_workspace() / ".lake/packages").glob("*/.lake/build/lib/lean"))
    env["LEAN_PATH"] = os.pathsep.join(map(str, [BASE / ".build", *packages]))
    results = {}
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        env["TMPDIR"] = tmp
        for module in ("CertS445Part1", "CertS445Base", "CertS445", "HPSAlgebraS445"):
            obj = Path(tmp) / f"{module}.olean"
            cmd = ["/usr/bin/time", "-v", str(ROOT / "scripts/build_queue.sh"),
                   "timeout", "-k", "5", "360", "lean", "-DwarningAsError=true",
                   f"--root={LEAN}", "-o", str(obj), str(UNIV / f"{module}.lean")]
            start = time.monotonic()
            proc = subprocess.run(cmd, cwd=ROOT, env=env, text=True, capture_output=True)
            elapsed = time.monotonic() - start
            print(module, proc.stdout[:500], proc.stderr, flush=True)
            proc.check_returncode()
            def get(key):
                return re.search(key + r".*?: (\S+)", proc.stderr)[1]
            user, system = map(float, (get("User time"), get("System time")))
            wall = re.search(r"\(h:mm:ss or m:ss\): (\S+)", proc.stderr)[1]
            results[module] = dict(wall_s=elapsed, time_v_wall=wall, user_s=user, system_s=system,
                                   cpu_s=round(user+system, 2), rss_kib=int(get("Maximum resident")),
                                   output_bytes=obj.stat().st_size, exit=proc.returncode,
                                   time_v=proc.stderr.replace(tmp, "<tmp>").replace(str(ROOT), "<root>"))
            (HERE / "timing.json").write_text(json.dumps(results, indent=2)+"\n")
if __name__ == "__main__":
    main()
