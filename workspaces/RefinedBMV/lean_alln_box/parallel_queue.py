"""Plan the existing box requests from verify.sh's local import/freshness rules."""
import argparse
import datetime
import fcntl
import json
import os
import shutil
import subprocess
import time
from graphlib import TopologicalSorter
from pathlib import Path

SRC = Path(__file__).resolve().parent
OBJ = SRC / ".olean_box"
QUEUE = OBJ / "build-requests"
STATE = QUEUE / "parallel"
PLAN = STATE / "plan.json"
HANDOFF = "000-enter-parallel-drain"
VERIFY = SRC / "verify.sh"


def pin_scope(worker, cpu, group):
    # Fedora/Ubuntu user managers may delegate only memory and pids. Use
    # the CPU actually selected by build_queue for all batch support tasks.
    if group.name != f"lean-box-build-{worker}.scope" or worker not in {"w1", "w2", "w3"}:
        raise ValueError(f"Unexpected build scope: {group}")
    for pid in (group / "cgroup.procs").read_text().split():
        for thread in (Path("/proc") / pid / "task").glob("*"):
            try:
                os.sched_setaffinity(int(thread.name), {cpu})
            except ProcessLookupError:
                continue


def pin_current_scope(pid=0):
    cpus = os.sched_getaffinity(pid)
    if len(cpus) != 1:
        raise RuntimeError(f"Expected single-CPU build_queue affinity, got {cpus}")
    cg = Path("/proc/self/cgroup").read_text().strip().split("::", 1)[1]
    pin_scope(os.environ["BOX_WORKER"], next(iter(cpus)), Path("/sys/fs/cgroup" + cg))


def closure(roots, parents):
    result = set()
    pending = list(roots)
    while pending:
        node = pending.pop()
        if node not in result:
            result.add(node)
            pending.extend(parents[node])
    return result


def legacy_argv():
    batches = []
    for proc in Path("/proc").glob("[0-9]*/cmdline"):
        try:
            args = proc.read_bytes().split(b"\0")
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
        if args[1:3] == [os.fsencode(VERIFY), b"--queued"]:
            batches.append({os.fsdecode(a) for a in args[3:] if a})
    if len(batches) != 1:
        raise RuntimeError(f"Expected one active legacy box batch, saw {len(batches)}")
    return batches[0]


def service_property(unit, prop):
    return subprocess.check_output(
        ["systemctl", "--user", "show", "-p", prop, "--value", unit], text=True
    ).strip()


def process_start(pid):
    try:
        return (Path("/proc") / str(pid) / "stat").read_text().rsplit(")", 1)[1].split()[19]
    except FileNotFoundError:
        return None


def record_legacy_owner():
    pid = int(service_property("lean-box-drain-queue.service", "MainPID"))
    birth = process_start(pid)
    if not birth:
        raise RuntimeError("Cannot identify original drain service")
    # Its foreground systemd-run executes the old build in a separate scope.
    for proc in Path("/proc").glob("[0-9]*/cmdline"):
        try:
            args = proc.read_bytes().split(b"\0")
            if args[1:3] != [os.fsencode(VERIFY), b"--queued"]:
                continue
            scope = (proc.parent / "cgroup").read_text().strip().split("/")[-1]
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
        if scope.startswith("run-") and scope.endswith(".scope"):
            with (STATE / "legacy-owner").open("x") as out:
                json.dump([pid, birth, scope], out)
            return
    raise RuntimeError("Cannot identify original build scope")


def recover_lane(plan, worker):
    with lock("queue.lock"):
        if worker == "w1":
            pid, birth, scope = json.loads((STATE / "legacy-owner").read_text())
            alive = process_start(pid) == birth
            if alive and os.getppid() != pid:
                raise RuntimeError("Original drain owns w1")
            legacy = plan["legacy"]
            old = QUEUE / (legacy + ".running")
            if old.exists():
                if alive or service_property(scope, "ActiveState") not in ("inactive", "failed"):
                    raise RuntimeError("Original compile still owns its request")
                old.rename(STATE / (legacy + ".json"))
        abandoned = list(STATE.glob("*." + worker + ".running"))
        if not abandoned:
            return
        if service_property(f"lean-box-build-{worker}.scope", "ActiveState") not in ("inactive", "failed"):
            raise RuntimeError(f"{worker} still has an active compile scope")
        for marker in abandoned:
            job = marker.name.removesuffix("." + worker + ".running")
            dest = STATE / (job + ".json")
            if job not in plan["jobs"] or dest.exists() or (QUEUE / (job + ".pass")).exists():
                raise RuntimeError(f"Ambiguous abandoned request: {job}")
            marker.rename(dest)


def policy_after(job, earlier):
    # All final build/audit requests retain their historical serial order.
    if not job.startswith("040-"):
        return True
    band = job[:7]
    if not earlier.startswith(band):
        return False
    if job.startswith(band + "b-"):
        return earlier.startswith(band + "a-")
    if job.startswith(band + "c-"):
        return earlier.startswith(band + "b-")
    if job.startswith(band + "z-"):
        return earlier.startswith(tuple(band + c for c in ("a-", "b-", "c-", "d-")))
    if job.endswith("-z-proof") and "-zz-shared-" in job:
        return earlier.startswith(job.removesuffix("-z-proof") + "-a-")
    return False


def prepare():
    if PLAN.exists():
        raise RuntimeError("A migration plan already exists")
    sources = {p.stem: p for p in SRC.glob("*.lean")}
    parents = {}
    for name, p in sources.items():
        deps = []
        with p.open() as stream:
            for line in stream:
                if line.startswith("namespace "):
                    break
                if line.startswith("import "):
                    dep = line.split()[1]
                    if dep in sources:
                        deps.append(dep)
        parents[name] = deps
    times = {}
    dirty = set()
    missing = set()
    for name in TopologicalSorter(parents).static_order():
        deps = parents[name]
        times[name] = max([sources[name].stat().st_mtime_ns] + [times[d] for d in deps])
        obj = OBJ / (name + ".olean")
        if not obj.exists():
            missing.add(name)
        if name in missing or obj.stat().st_mtime_ns < times[name] or dirty.intersection(deps):
            dirty.add(name)
    running, = QUEUE.glob("*.running")
    live = legacy_argv()
    files = sorted([running, *QUEUE.glob("*.json")])
    if files[0] != running:
        raise RuntimeError("Legacy worker is not the first job")
    modules = sorted(sources)
    index = {n: i for i, n in enumerate(modules)}
    reads, writes, jobs = {}, {}, {}
    for p in files:
        name = p.stem
        args = json.loads(p.read_text())
        a = [s for s in args if s != "--large-imports"]
        mode, *roots = a
        if mode not in ("--resume", "--audit", "--audit-closure"):
            raise ValueError(args)
        deps = closure(roots or modules, parents)
        write = deps & dirty if mode == "--resume" else set()
        if p == running:
            if not live <= deps:
                raise RuntimeError("Legacy argv is outside its request closure")
            write |= live
        # If two requests could write/read one another's objects, the original
        # lexical order is an acyclic, conservative serialization of the pair.
        conflicts = [j for j in jobs if writes[j] & deps or reads[j] & write]
        policy = [j for j in jobs if policy_after(name, j)]
        jobs[name] = dict(args=args, read_count=len(deps),
                          outputs=sorted(index[m] for m in write),
                          object_conflicts=conflicts, barriers=policy,
                          after=sorted(set(conflicts + policy)))
        reads[name], writes[name] = deps, write
    STATE.mkdir(exist_ok=True)
    record_legacy_owner()
    for job, entry in jobs.items():
        (STATE / (job + ".outputs")).write_text(
            "".join(modules[i] + "\n" for i in entry["outputs"]))
    data = dict(time=datetime.datetime.now().astimezone().isoformat(), modules=modules,
                parents=[[index[d] for d in parents[n]] for n in modules],
                legacy=running.stem, missing=len(missing), stale=len(dirty - missing),
                jobs=jobs)
    with PLAN.open("x") as f:
        json.dump(data, f, separators=(",", ":"))
    print(f"jobs={len(jobs)} legacy={running.stem} missing={len(missing)} stale={len(dirty-missing)}")


def lock(name):
    fp = (STATE / name).open("a")
    fcntl.flock(fp, fcntl.LOCK_EX)
    return fp


def migrate(plan):
    # The old shell is busy inside one known batch. Publish its handoff first,
    # so it cannot take another normal request once migration begins.
    with lock("queue.lock"):
        legacy = plan["legacy"]
        if not (QUEUE / (legacy + ".running")).exists() or not legacy_argv():
            raise RuntimeError("Legacy batch changed before migration")
        expected = set(plan["jobs"]) - {legacy}
        ready = {p.stem for p in QUEUE.glob("*.json")}
        if ready != expected:
            raise RuntimeError("Pending request list changed")
        for name in sorted(ready):
            if json.loads((QUEUE / (name + ".json")).read_text()) != plan["jobs"][name]["args"]:
                raise RuntimeError(f"Request changed: {name}")
        marker = QUEUE / (HANDOFF + ".prepared")
        marker.write_text(json.dumps(["--parallel-drain"]) + "\n")
        marker.rename(QUEUE / (HANDOFF + ".json"))
        for name in sorted(ready):
            (QUEUE / (name + ".json")).rename(STATE / (name + ".json"))
        (STATE / "enabled").touch()


def claim(plan, worker):
    jobs = plan["jobs"]
    with lock("queue.lock"):
        if not (STATE / "enabled").is_file():
            raise RuntimeError("Migration is incomplete")
        passed = {p.stem for p in QUEUE.glob("*.pass")}
        if (STATE / "stop-after-042").exists() and "042-phase4a-box-final-audit" in passed:
            return ""
        pending = sorted(p.stem for p in STATE.glob("*.json") if p != PLAN)
        if not pending:
            active = any(STATE.glob("*.running")) or (QUEUE / (plan["legacy"] + ".running")).exists()
            if active:
                return None
            if set(jobs) - passed:
                raise RuntimeError("Unfinished jobs remain; inspect failure markers")
            (STATE / "complete").touch()
            return ""
        available = [j for j in pending if set(jobs[j]["after"]) <= passed]
        if not available:
            if not any(STATE.glob("*.running")) and not (QUEUE / (plan["legacy"] + ".running")).exists():
                raise RuntimeError("No runnable request; inspect failed or missing predecessors")
            return None
        prefix = "040-05-a-" if worker == "w2" else "040-04-zz-"
        first = not any(k in passed and k.startswith(prefix) for k in jobs)

        def priority(j):
            lane = (worker == "w1" and j.startswith("040-04-a-")
                    or worker == "w2" and j.startswith("040-05-a-")
                    or worker == "w3" and "-zz-shared-" in j and "-a-" in j)
            # First take a short real batch in each new lane to validate its entry point.
            count = len(jobs[j]["outputs"]) if worker in ("w2", "w3") and first else 0
            return (not lane, count, j)
        name = min(available, key=priority)
        path = STATE / (name + ".json")
        if json.loads(path.read_text()) != jobs[name]["args"]:
            raise RuntimeError(f"Request changed: {name}")
        path.rename(STATE / (name + "." + worker + ".running"))
        return name


def drain(plan, worker):
    # A fixed lane lock also bounds worker count if someone restarts a unit.
    with (STATE / (worker + ".lock")).open("a") as lane:
        fcntl.flock(lane, fcntl.LOCK_EX | fcntl.LOCK_NB)
        recover_lane(plan, worker)
        while True:
            if shutil.disk_usage(OBJ).free < 505 * 2**30:
                print(f"{time.time():.3f} WAIT_NVME {worker} free={shutil.disk_usage(OBJ).free // (2**30)}GiB", flush=True)
                time.sleep(60)
                continue
            name = claim(plan, worker)
            if name is None:
                time.sleep(10)
                continue
            if not name:
                return
            env = dict(os.environ, BOX_PARALLEL_JOB=name, BOX_WORKER=worker)
            log = STATE / (name + ".log")
            print(f"{time.time():.3f} START {worker} {name}", flush=True)
            with log.open("ab") as out:
                rc = subprocess.run(["bash", VERIFY, *plan["jobs"][name]["args"]],
                                    cwd=SRC, stdout=out, stderr=out, env=env).returncode
            nvme_pause = False
            if rc == 2 and log.exists():
                tail = log.read_bytes()[-512:]
                nvme_pause = b"NVMe free space near 500 GiB floor" in tail
            with lock("queue.lock"):
                if nvme_pause:
                    (STATE / (name + "." + worker + ".running")).rename(STATE / (name + ".json"))
                else:
                    status = ".pass" if rc == 0 else ".failed"
                    dest = QUEUE / (name + status)
                    if dest.exists():
                        raise RuntimeError(f"Preserving existing status: {dest}")
                    (STATE / (name + "." + worker + ".running")).rename(dest)
            if nvme_pause:
                print(f"{time.time():.3f} PAUSE_NVME {worker} {name} (requeued)", flush=True)
                time.sleep(60)
                continue
            print(f"{time.time():.3f} END {worker} {name} exit={rc}", flush=True)
            if rc:
                raise SystemExit(rc)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("prepare", "migrate", "pin", "w1", "w2", "w3"))
    action = parser.parse_args().action
    if action == "pin":
        pin_current_scope()
    elif action == "prepare":
        prepare()
    else:
        plan = json.loads(PLAN.read_text())
        if action == "migrate":
            migrate(plan)
        else:
            drain(plan, action)
