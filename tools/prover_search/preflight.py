"""Bounded, CPU-only checks for the dry-check command."""

from concurrent.futures import ProcessPoolExecutor
from dataclasses import asdict, replace
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

from . import gpu_guard, supervisor
from .axiom_guard import guard, Rejected
from .budget_ledger import Ledger, Blocked, FROZEN, CAPS, BATCH_CAP, proc_start
from .lean_verifier import Task, Verifier, pool, project
from .sandbox import Sandbox

CPU = gpu_guard.Card(0, "CPU", 0, 0, 0)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def samples():
    frontier = Task("def P : Prop := (True ∧ True) = True", "frontier", prop="P")
    regression = Task(
        "namespace Demo\ndef same {α : Type u} (x : α) := x\nend Demo", "Demo.regression",
        scope=("namespace Demo\nsection\nuniverse u\nvariable {α : Type u} (x : α) "
               "(h : True) (extra : same x = x)\ninclude h"),
        closing="end\nend Demo", signature=": same x = x", reference="by rfl")
    return frontier, regression


def lean_checks(box):
    a, b = samples()
    for text in ('by sorry', 'by native_decide', 'by trivial\n#eval IO.println "hi"',
                 'by\n set_option\n debug.skipKernelTC true\n trivial', 'by\naxiom x : True',
                 'by exact «sorryAx»', 'by exact Lean.«ofReduceBool»', 'by /- /- -/',
                 'by exact r##"abc"#', "by exact 'x", 'by exact «open'):
        try:
            guard(text)
        except Rejected as exc:
            print(json.dumps(dict(body=text, rejected=str(exc)), ensure_ascii=False))
        else:
            raise RuntimeError(f"unguarded: {text}")

    def run(item):
        name, task, body, expected = item
        start = monotonic()
        try:
            report = Verifier(box, task).verify(body)
        except Rejected as exc:
            report = str(exc)
            require(expected and expected in report.lower(), f"{name}: unexpected rejection {report}")
        else:
            require(not expected, f"{name}: accepted")
        return f"{name} {monotonic()-start:.2f}s {report.strip()[:280]}"

    class WrongSignature(Task):
        @property
        def header(self):
            return "theorem regression : x = x ∧ True := "

    cases = [
        ("Prop", a, """by
  /- /- #eval -/ IO sorry -/
  let «value» := r##"sorry " #eval"##
  let c := 'a'
  apply propext
  simp""", None),
        ("regression", b, b.reference, None),
        ("wrong proof", a, "by exact (1 : Nat)", "type mismatch"),
        ("extra command", a, "by trivial\nnonexistent_command", "invalid single term"),
        ("wrong Prop", replace(a, scope="variable (extra : P)\ninclude extra"), "by exact extra", "type mismatch"),
        ("wrong theorem", WrongSignature(**vars(b)), "by exact ⟨rfl, trivial⟩", "type mismatch"),
        ("axiom", replace(a, shared=a.shared + "\naxiom fake : P"), "by exact fake",
         "nonstandard axioms"),
    ]
    with pool(4) as workers:
        for line in workers.map(run, cases):
            print(line, flush=True)


def new_ledger(path, budget=200):
    path.write_text(json.dumps(dict(budget_gpuh=budget, approval_source={"mode": "cpu"},
                                    hard_rules=["simulation"], entries=[])))
    return Ledger(path, lambda _: True)


def reserve_once(path):
    try:
        Ledger(path, lambda _: True).reserve("concurrent", "A", [CPU], 4140)
        return 1
    except Blocked:
        return 0


def refused(ledger, arm, amount, reason):
    try:
        ledger.reserve("blocked", arm, [CPU], amount)
    except Blocked as exc:
        require(reason in str(exc), str(exc))
    else:
        raise RuntimeError("missing budget block")


def ledger_checks(folder):
    require(sum(CAPS.values()) == BATCH_CAP, "budget mismatch")
    path = folder / "concurrent.json"
    ledger = new_ledger(path)
    with ProcessPoolExecutor(4) as workers:
        require(sum(workers.map(reserve_once, [path]*8)) == 1, "concurrent reservation")
    refused(ledger, "A", 120, "arm cap")
    data = json.loads(path.read_text())
    e, = data["entries"]
    require(e["status"] == "reconciled_conservative" and e["actual_gpu_seconds"] == 4140
            and data["approval_source"]["mode"] == "cpu" and data["hard_rules"] == ["simulation"],
            "incorrect conservative recovery")
    print("flock 1/8 accepted, crash reconciled_conservative 4140/4140, arm cap rejected")
    refused(new_ledger(folder / "global.json", 1), "A", 4140, "global cap")
    for reason in ("live worker", "GPU residual", "overdue"):
        ledger = new_ledger(folder / (reason + ".json"))
        e = ledger.reserve("lost", "B", [CPU], 120)
        with ledger.transaction() as data:
            row = data["entries"][0]
            row["proc_start_time"] -= 1  # simulate PID reuse
            if reason == "live worker":
                row["tracked_pids"] = [dict(pid=os.getpid(), proc_start_time=proc_start(os.getpid()))]
            if reason == "GPU residual":
                ledger.released = lambda _: False
            if reason == "overdue":
                row["started_boottime_ns"] -= 125 * 10**9
        refused(ledger, "C", 120, FROZEN)
        data = json.loads(ledger.path.read_text())
        row = data["entries"][0]
        require(data["reserved_gpu_seconds"] == 120 and row["status"] == FROZEN, "not frozen")
        if reason == "overdue":
            require(row["actual_gpu_seconds"] >= 125, "overrun lost")
        print(reason, FROZEN, "reserved", 120, "measured", row["actual_gpu_seconds"])
    # Verify _recover proactively reaps a verified own orphan process and reconciles conservatively.
    reap_ledger = new_ledger(folder / "reap_orphan.json")
    reap_ledger.reserve("lost_orphan", "B", [CPU], 120)
    sleeper = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(30)"], start_new_session=True)
    try:
        with reap_ledger.transaction() as data:
            row = data["entries"][0]
            row["proc_start_time"] -= 1
            row["tracked_pids"] = [dict(pid=sleeper.pid, proc_start_time=proc_start(sleeper.pid))]
        reap_ledger.reserve("after_reap", "C", [CPU], 120)
        sleeper.wait(timeout=5)
        data = json.loads(reap_ledger.path.read_text())
        require(data["entries"][0]["status"] == "reconciled_conservative"
                and data["entries"][0]["actual_gpu_seconds"] == 120, "orphan reap reconciliation failed")
        print("crash orphan reaped and reconciled_conservative 120/120")
    finally:
        if sleeper.poll() is None:
            sleeper.kill()
            sleeper.wait()


def orphan_check(folder):
    path = folder / "orphan.json"
    new_ledger(path)
    # The orchestrator dies after spawning a TERM-resistant worker.
    worker = """import os,signal,time,sys
signal.signal(signal.SIGTERM,signal.SIG_IGN)
open(sys.argv[1],"w").write(str(os.getpid()))
time.sleep(45)
"""
    parent = """import os,signal,subprocess,sys,time,pathlib
subprocess.Popen([sys.executable,"-c",sys.argv[1],sys.argv[2]])
while not pathlib.Path(sys.argv[2]).exists(): time.sleep(.01)
os.kill(os.getpid(),signal.SIGKILL)
"""
    ready = folder / "worker"
    script = """from tools.prover_search.preflight import *
supervisor.supervise(Ledger(sys.argv[1], lambda _:True),"orphan","A",[CPU],
    [sys.executable,"-c",*sys.argv[2:]],amount=120,inventory=lambda:{"CPU":CPU})
"""
    subprocess.run([sys.executable, "-c", script, str(path), parent, worker, str(ready)],
                   start_new_session=True, check=True, timeout=20)
    row = json.loads(path.read_text())["entries"][0]
    pid = int(ready.read_text())
    require(row["status"] == "aborted" and row["settlement_note"] == "orchestrator exit -9"
            and proc_start(pid) is None and pid in {p["pid"] for p in row["tracked_pids"]},
            "orphan cleanup failed")
    print("orchestrator SIGKILL, TERM-resistant worker reaped, status=aborted")



def repair_check(box, config):
    from .orchestrator import search
    task, _ = samples()
    item = dict(task=asdict(task), seed=42, context=task.shared)
    config = dict(config, samples=1, repair_width=1)

    def simulate(prompt, n, seed, end):
        if seed == 42:
            return ["by exact (1 : Nat)"]
        require("Type mismatch" in prompt and '"endPos"' in prompt, "missing JSON feedback")
        return ["by apply propext; simp"]

    result = search(item, config, Verifier(box, task), simulate, monotonic() + 45)
    require(result["status"] == "verified" and result["llm_calls"] == 2, "repair failed")
    print("simulated generation, real Lean JSON repair", result["audit"])


def dry_check(config):
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        snapshot = folder / "snapshot"
        (snapshot / ".lake").mkdir(parents=True)
        project(snapshot)
        box = Sandbox(snapshot, folder / "slots")
        print(box.check())
        print(box.run(["lake", "env", "lean", "--version"], snapshot).stdout.strip())
        print("LEAN_PATH", box.run(["lake", "env", "printenv", "LEAN_PATH"], snapshot).stdout.strip())
        ledger_checks(folder)
        orphan_check(folder)
        lean_checks(box)
        repair_check(box, config)
