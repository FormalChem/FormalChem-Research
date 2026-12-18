"""Build the shell certificates against the Stage 2 objects and audit their theorems."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
import subprocess
import sys
import time
from build_stage3_universal import BUILD, LEAN, audit_one, build_one, declared_names, lake_workspace


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--incremental", action="store_true")
    args = parser.parse_args()
    env = os.environ.copy()
    for key, value in (("CRNT_BUILD_SLOTS", "8"), ("CRNT_LEAN_THREADS", "2"),
                       ("CRNT_LAKE_JOBS", "1")):
        env.setdefault(key, value)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env["PATH"]
    workspace = lake_workspace()
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                    cwd=workspace, env=env, text=True).strip()
    env["LEAN_PATH"] = paths + os.pathsep + str(BUILD)
    directory = LEAN / "W4Ionization/Universal"
    bridge = directory / "CeilingSharpBridge.lean"
    sources = sorted(directory.glob("CeilingSharpData*.lean")) + [bridge]
    expected = {"variational_ceiling_sharp", "variational_ceiling_sharp_toReal"}
    if not expected <= set(declared_names(bridge)):
        sys.exit("Missing sharp ceiling declaration")
    def entry(source):
        rel = source.relative_to(LEAN)
        return rel, ".".join(rel.with_suffix("").parts)

    started = time.monotonic()
    workers = min(3, int(env["CRNT_BUILD_SLOTS"]))
    with ThreadPoolExecutor(max_workers=workers) as pool:
        # All three data modules depend solely on Stage 2.
        builds = [pool.submit(build_one, *entry(source), workspace, env, args.incremental)
                  for source in sources if source != bridge]
        for build in builds:
            build.result()
        build_one(*entry(bridge), workspace, env, args.incremental)
        print(f"Build including queue: {time.monotonic() - started:.2f}s", flush=True)
        audits = [pool.submit(audit_one, *entry(source), workspace, env)
                  for source in sources if declared_names(source)]
        count = sum(job.result() for job in audits)
    print(f"Audited {count} public declarations")


if __name__ == "__main__":
    main()
