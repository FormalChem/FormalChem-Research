"""Dedicated Linux supervisor. Run in a fresh session with no unrelated children."""

import ctypes
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

from . import gpu_guard
from .budget_ledger import Blocked, clock, proc_start, alive, FROZEN


def windows(cap):
    if cap < 120:
        raise Blocked("insufficient shutdown margin")
    return min(cap - 60, cap * 95 // 100), cap - 30, cap - 15


def descendants():
    """Follow only children of this dedicated subreaper, including detached workers."""
    pending, workers = [os.getpid()], {}
    while pending:
        parent = pending.pop()
        for file in Path(f"/proc/{parent}/task").glob("*/children"):
            try:
                children = file.read_text().split()
            except (FileNotFoundError, ProcessLookupError):
                continue
            for child in map(int, children):
                start = proc_start(child)
                if start is not None and child not in workers:
                    workers[child] = start
                    pending.append(child)
    return workers


def signal_owned(workers, sig):
    # pidfds also cover vLLM workers and sandbox hosts that created new sessions.
    for pid, start in workers.items():
        try:
            fd = os.pidfd_open(pid)
            try:
                if alive(pid, start):
                    signal.pidfd_send_signal(fd, sig)
            finally:
                os.close(fd)
        except ProcessLookupError:
            pass


def reap(process):
    if process.poll() is not None:
        try:
            while os.waitpid(-1, os.WNOHANG)[0]:
                pass
        except ChildProcessError:
            pass
    return descendants()


def terminate(process, cutoff):
    for sig, wait in ((signal.SIGTERM, 1), (signal.SIGKILL, 10)):
        until = min(cutoff, clock() + wait * 10**9)
        while True:
            workers = reap(process)
            if not workers:
                return
            # A live child in the original group pins its PGID. Do not signal
            # a numeric PGID recovered from the ledger.
            for pid, start in workers.items():
                try:
                    if alive(pid, start) and os.getpgid(pid) == process.pid:
                        os.killpg(process.pid, sig)
                        break
                except ProcessLookupError:
                    continue
            signal_owned(workers, sig)
            if clock() >= until:
                break
            time.sleep(0.05)


# If the supervisor dies before the durable PID record, EOF prevents exec.
_GATE = """
import os, sys
fd = int(sys.argv[1])
go = os.read(fd, 1)
os.close(fd)
if go != b'1':
    sys.exit(125)
os.execvp(sys.argv[2], sys.argv[2:])
"""


def supervise(ledger, run_id, arm, cards, command, *, amount=None, inventory=gpu_guard.inventory):
    if os.getsid(0) != os.getpid() or descendants():
        raise RuntimeError("requires an independent childless supervisor session")
    if ctypes.CDLL(None).prctl(36, 1, 0, 0, 0):  # PR_SET_CHILD_SUBREAPER
        raise OSError("cannot adopt orphan workers")
    stopping = False

    def stop(*_):
        nonlocal stopping
        stopping = True

    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, stop)
    e = ledger.reserve(run_id, arm, cards, amount)
    attempt = e["attempt_id"]
    cap = e["reserved_gpu_seconds"] // len(cards)
    soft, term, kill = windows(cap)
    cutoff = e["started_boottime_ns"] + cap * 10**9
    env = dict(os.environ, CUDA_DEVICE_ORDER="PCI_BUS_ID",
               CUDA_VISIBLE_DEVICES=",".join(e["gpu_uuids"]), HF_HUB_OFFLINE="1",
               PROBE_ATTEMPT=attempt, PROBE_SOFT_NS=str(cutoff - (cap-soft)*10**9))
    env.pop("HF_ENDPOINT", None)
    process = None
    status, note, tracked = "aborted", "launch error", {}
    try:
        read, write = os.pipe()
        try:
            process = subprocess.Popen([sys.executable, "-c", _GATE, str(read), *command],
                                       env=env, start_new_session=True, pass_fds=(read,))
            tracked = {process.pid: proc_start(process.pid)}
            registered = ledger.update(attempt, tracked, pgid=process.pid)
            if registered["status"] != "running":
                raise Blocked("worker not admitted")
            if stopping or clock() >= int(env["PROBE_SOFT_NS"]):
                raise Blocked("launch interrupted")
            os.write(write, b"1")
        finally:
            os.close(read)
            os.close(write)
        next_check = 0
        sent_soft = sent_term = False
        note = "worker failure"
        while not stopping:
            now = (clock() - e["started_boottime_ns"]) / 1e9
            if now >= kill:
                status, note = "circuit_broken", "T_kill"
                signal_owned(descendants(), signal.SIGKILL)
                break
            if process.poll() is not None:
                if not sent_term:
                    status = "completed" if process.returncode == 0 else "aborted"
                    note = f"orchestrator exit {process.returncode}"
                break
            if now >= term and not sent_term:
                sent_term = True
                status, note = "circuit_broken", "T_term"
                signal_owned(descendants(), signal.SIGTERM)
            elif now >= soft and not sent_soft:
                sent_soft = True
                process.send_signal(signal.SIGUSR1)
            if now >= next_check:
                cards_now = inventory()
                workers = descendants()
                tracked.update(workers)
                if gpu_guard.foreign(cards_now, e["gpu_uuids"], workers):
                    status, note = "aborted", "foreign_gpu_contention"
                    break
                try:
                    if ledger.update(attempt, tracked)["status"] == FROZEN:
                        raise Blocked(FROZEN)
                except BlockingIOError:
                    pass
                next_check = now + 10
            time.sleep(0.2)
    finally:
        if process:
            tracked.update(descendants())
            terminate(process, cutoff)
        result = ledger.update(attempt, tracked, status=status, note=note)
    if result["status"] == FROZEN:
        raise Blocked(FROZEN)
    return result
