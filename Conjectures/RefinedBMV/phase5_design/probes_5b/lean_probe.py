"""Run single-process Lean probes from the repo root. Keep build products temporary."""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]
ROOT = BASE.parents[1]


def run(inputs, *, frozen=True):
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake", prefix="bmv5b_") as tmp:
        deps = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                       cwd=ROOT, text=True).strip()
        paths = [tmp]
        if frozen:
            # Probe modules such as Interfaces have namesakes in the proof suite.
            # Only expose the two frozen dependencies to the probe.
            deps_dir = Path(tmp, "base")
            deps_dir.mkdir()
            paths.append(str(deps_dir))
            for name in ("Foundation", "ArakiLiebThirring"):
                obj = ROOT / ".lake" / "bmv" / (name + ".olean")
                if obj.exists():
                    (deps_dir / obj.name).symlink_to(obj)
        env = dict(os.environ, TMPDIR=tmp, LEAN_PATH=os.pathsep.join([*paths, deps]))
        def launch(args):
            return subprocess.run(args, env=env, cwd=ROOT,
                                  text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        tool = launch(["lean", "--version"])
        info = {"version": tool.stdout.splitlines()[0], "modules": []}
        for mod, source in inputs:
            path = Path(tmp, mod + ".lean")
            path.write_text(source)
            obj = path.with_suffix(".olean")
            proc = launch(["/usr/bin/time", "-f", "METRIC %e %M %x", "lean", "-j1", "-R", tmp,
                           "-o", str(obj), str(path)])
            output = proc.stdout.replace(tmp + "/", "").replace(str(ROOT) + "/", "")
            print(output, flush=True)
            t, mem, code = next(l.split()[1:] for l in output.splitlines() if l.startswith("METRIC "))
            info["modules"].append(dict(name=mod, lines=len(source.splitlines()),
                bytes=obj.stat().st_size if obj.exists() else 0, wall_s=float(t),
                max_rss_KiB=int(mem), exit=int(code), stdout=output))
            if proc.returncode:
                break
    return info

if __name__ == "__main__":
    result = run([(Path(n).stem, (HERE/n).read_text()) for n in sys.argv[1:]])
    if all(m["exit"] == 0 for m in result["modules"]):
        data = json.dumps(result, ensure_ascii=False, indent=2)
        if not any(p in data for p in (str(Path.home()), str(Path.home().resolve()), str(ROOT))):
            (HERE/(result["modules"][0]["name"]+".json")).write_text(data+"\n")
    else:
        sys.exit(1)
