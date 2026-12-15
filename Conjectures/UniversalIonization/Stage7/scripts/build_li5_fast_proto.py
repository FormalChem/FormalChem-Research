"""Build the Init checker, soundness bridge and mini-tree in a temporary module root."""
import argparse
import shlex
import os
import json
from pathlib import Path
import subprocess
import tempfile
from decimal import Decimal
import sys
from audit_all_w4 import ENV, workspace
from build_lithium import REPO, TRACK, LEAN_ROOT, MODULE, MODULE_PATH


def environment(out):
    ws = workspace()
    env = dict(ENV, LEAN_NUM_THREADS="1")
    env["LEAN_PATH"] = os.pathsep.join((str(out), subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], env=env, cwd=ws, text=True).strip()))
    return ws, env


def compile_module(out, name, source=None, timed=False):
    ws, env = environment(out)
    root = out if source else LEAN_ROOT
    source = source or LEAN_ROOT/MODULE_PATH/(name+".lean")
    dest = out/MODULE_PATH/(name+".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    cmd = ["lean", "-DwarningAsError=true", "--root="+str(root), "-o", str(dest), str(source)]
    if timed:
        report = out / (name+".time")
        cmd = ["/usr/bin/time", "-v", "-o", str(report), *cmd]
        env["LC_ALL"] = "C"
    subprocess.run(cmd, cwd=ws, env=env, check=True)
    return dest


def measured_cost(path, count, leaves):
    stats = {}
    for line in path.read_text().splitlines():
        if ": " in line:
            label, value = line.strip().rsplit(": ", 1)
            stats[label] = value
    print(path.read_text(), end="")
    cpu = sum(Decimal(stats[k]) for k in ("User time (seconds)", "System time (seconds)"))
    elapsed = Decimal(0)
    for field in stats["Elapsed (wall clock) time (h:mm:ss or m:ss)"].split(":"):
        elapsed = 60*elapsed + Decimal(field)
    rss = int(stats["Maximum resident set size (kbytes)"])
    return dict(batch_leaves=count, cpu_s_per_leaf=str(cpu/count),
                wall_s_per_leaf=str(elapsed/count), rss_KiB=rss,
                rss_GiB=str(Decimal(rss)/2**20), raw_projected_cpu_hours=str(cpu/count*leaves/3600))


def core_audit_source(out):
    # verify_axioms.sh requires theorem declarations. Core contains definitions only.
    path = out / "AuditCore.lean"
    path.write_text(f"""import {MODULE}.Li5FastCore
import Lean
open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == `{MODULE}.Li5FastCore then
        for ax in ← collectAxioms name do
          unless [`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError m!"unexpected axiom {{ax}} in {{name}}"
        count := count + 1
  if count == 0 then throwError "missing Core declarations"
  logInfo m!"Li5FastCore audited {{count}} declarations"
""")
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--benchmark", action="store_true")
    parser.add_argument("--compression", action="store_true",
                        help="include the seeded parent refits and eight-slot projections")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        sys.path.insert(0, str(TRACK/"probes/li5_p2_breakthrough"))
        import bench_fast_li5
        sources = bench_fast_li5.mini_sources()
        for template in (LEAN_ROOT / MODULE_PATH).glob("Li5Fast*.lean.in"):
            sources[template.name.removesuffix(".lean.in")] = template.read_text()
        ws, env = environment(out)
        folder = out / MODULE_PATH
        folder.mkdir(parents=True, exist_ok=True)
        commands = []
        for suffix in ("Core", "Sound", "Mini0", "Mini1", "Proto"):
            name = "Li5Fast"+suffix
            root = out if name in sources else LEAN_ROOT
            path = root/MODULE_PATH/(name+".lean")
            if name in sources:
                path.write_text(sources[name])
            commands.append(shlex.join(["lean", "-DwarningAsError=true", "--root="+str(root),
                                        "-o", str(folder/(name+".olean")), str(path)]))
        commands.append(shlex.join(["lean", "-DwarningAsError=true", str(core_audit_source(out))]))
        subprocess.run(["bash", "-ec", "\n".join(commands)],
                       cwd=ws, env=env, check=True)

        audits = [("Sound", ["checkLi5TreeAtFast_sound", "checkLi5TreeFast_root_sound"]),
                  ("Mini0", ["shard0_ok"]), ("Mini1", ["shard1_ok"]),
                  ("Proto", ["li5_fast_mini_sound", "li5_fast_mini_fibre"])]
        for suffix, decls in audits:
            probe = f"import {MODULE}.Li5Fast{suffix}\nimport Lean\nopen Lean in\nrun_cmd do\n"
            for name in decls:
                probe += f"""  for ax in ← collectAxioms `{MODULE}.{name} do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"unexpected axiom {{ax}} in {name}"
"""
            subprocess.run(["lean", "-j1", "--stdin"], input=probe, text=True, env=env,
                           cwd=ws, check=True)
        if args.benchmark or args.compression:
            dest, count, leaves = bench_fast_li5.benchmark(out, compile_module)
            cost = measured_cost(out/"FastBench.time", count, leaves)
            cost["olean_bytes"] = dest.stat().st_size
            print(json.dumps(cost))
            if args.compression:
                bench_fast_li5.compression(bench_fast_li5.DATA, 20261212, 300, cost)


if __name__ == "__main__":
    main()
