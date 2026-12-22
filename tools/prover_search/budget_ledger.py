"""Single-writer transactional reservations. No heartbeats are used to refund time."""

from contextlib import contextmanager
from datetime import datetime, timezone, timedelta
from decimal import Decimal
import fcntl
import json
import os
from pathlib import Path
import signal
import time
from uuid import uuid4

from . import gpu_guard

BATCH = "wave1_probe_v1"
CAPS = {"warmup": 900, "A": 4140, "B": 5220, "C": 4140}
BATCH_CAP = 14400
ACTIVE = {"reserved", "running"}
FINAL = {"completed", "aborted", "circuit_broken", "reconciled_conservative"}
FROZEN = "frozen_unverified"
BOOT = Path("/proc/sys/kernel/random/boot_id").read_text().strip()


class Blocked(RuntimeError):
    pass


def clock():
    return time.clock_gettime_ns(time.CLOCK_BOOTTIME)


def utc():
    return datetime.now(timezone.utc).isoformat()


def proc_start(pid):
    try:
        fields = Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()
        if fields[0] in ("Z", "X"):
            return None
        return int(fields[19])
    except (FileNotFoundError, ProcessLookupError, IndexError, ValueError):
        return None


def alive(pid, start):
    return start is not None and proc_start(pid) == start


def group_alive(pgid):
    if not pgid:
        return False
    try:
        os.killpg(pgid, 0)  # existence only, no signal delivered
        return True
    except ProcessLookupError:
        return False


def elapsed(entry):
    delta = clock() - entry["started_boottime_ns"]
    if entry["boot_id"] != BOOT or delta < 0:
        return None
    return ((delta + 999_999_999) // 1_000_000_000) * entry["num_gpus"]


def _reap_tracked_orphans(entry):
    """Terminate verified own tracked PIDs (matched by boot_id + /proc starttime) on crash recovery."""
    if entry.get("boot_id") != BOOT:
        return
    me = os.getpid()
    tracked = [(p.get("pid"), p.get("proc_start_time")) for p in entry.get("tracked_pids", [])
               if p.get("pid") and p.get("pid") != me and p.get("proc_start_time") is not None]
    if not tracked:
        return
    for sig, wait_s in ((signal.SIGTERM, 1.5), (signal.SIGKILL, 1.0)):
        live = [(pid, st) for pid, st in tracked if alive(pid, st)]
        if not live:
            return
        for pid, st in live:
            try:
                fd = os.pidfd_open(pid)
                try:
                    if alive(pid, st):
                        signal.pidfd_send_signal(fd, sig)
                finally:
                    os.close(fd)
            except (ProcessLookupError, PermissionError, OSError):
                pass
        deadline = time.monotonic() + wait_s
        while time.monotonic() < deadline:
            if not any(alive(pid, st) for pid, st in live):
                return
            time.sleep(0.05)


def write(path, data):
    data["updated_at"] = datetime.now(timezone(timedelta(hours=8))).isoformat()
    tmp = path.parent / f".{path.name}.tmp.{os.getpid()}.{uuid4().hex[:8]}"
    try:
        with tmp.open("x") as out:
            json.dump(data, out, ensure_ascii=False, indent=2, allow_nan=False)
            out.flush()
            os.fsync(out.fileno())
        os.replace(tmp, path)
    except Exception:
        try:
            tmp.unlink(missing_ok=True)
        except OSError:
            pass
        raise
    fd = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def seconds(value):
    if type(value) is not int or value < 0:
        raise Blocked("invalid gpu_seconds")
    return value


def totals(rows):
    used = reserved = frozen = 0
    for entry in rows:
        amount = seconds(entry["reserved_gpu_seconds"])
        if entry["status"] in FINAL:
            used += seconds(entry["actual_gpu_seconds"])
        elif entry["status"] in ACTIVE:
            reserved += amount
        elif entry["status"] == FROZEN:
            frozen += amount
            reserved += amount
            # Charge measured overrun on top of the entire frozen reservation.
            used += max(0, seconds(entry["actual_gpu_seconds"] or 0) - amount)
        else:
            raise Blocked("unknown ledger state")
    return dict(used_gpu_seconds=used, reserved_gpu_seconds=reserved, frozen_gpu_seconds=frozen)


def charge(rows):
    t = totals(rows)
    return t["used_gpu_seconds"] + t["reserved_gpu_seconds"]


def summarize(data):
    rows = data["entries"]
    budget = int(Decimal(str(data["budget_gpuh"])) * 3600)
    if not 0 < budget <= 720000:
        raise Blocked("invalid global budget")
    data.update(schema_version=2, budget_gpu_seconds=budget, **totals(rows))
    data["remaining_gpu_seconds"] = budget - charge(rows)
    for key in ("remaining", "used", "reserved"):
        data[key + "_gpuh"] = round(data[key + "_gpu_seconds"] / 3600, 6)
    batch = data.setdefault("batches", {}).setdefault(BATCH, {})
    batch.update(cap_gpu_seconds=BATCH_CAP, cap_gpuh=4.0,
                 **totals(e for e in rows if e["batch_id"] == BATCH))


class Ledger:
    def __init__(self, path, released=gpu_guard.released):
        self.path = Path(path)
        self.released = released

    @contextmanager
    def transaction(self, *, heartbeat=False):
        with self.path.with_suffix(".lock").open("a") as lock:
            # A busy writer must never suspend the watchdog past its kill window.
            fcntl.flock(lock, fcntl.LOCK_EX | (fcntl.LOCK_NB if heartbeat else 0))
            data = json.loads(self.path.read_text())
            if data.get("schema_version", 1) not in (1, 2):
                raise Blocked("unknown ledger version")
            if not data["entries"] and (data.get("used_gpuh") or data.get("reserved_gpuh")):
                raise Blocked("unattributed legacy charges")
            if data.get("schema_version", 1) == 1 and data["entries"]:
                raise Blocked("legacy entries require reconciliation")
            summarize(data)
            yield data
            summarize(data)
            write(self.path, data)

    def _finish(self, entry, status, note):
        try:
            clear = (entry["boot_id"] == BOOT and not group_alive(entry["worker_pgid"])
                     and all(p["proc_start_time"] is not None and not alive(p["pid"], p["proc_start_time"])
                             for p in entry["tracked_pids"])
                     and self.released(entry["gpu_uuids"]))
        except Exception:
            clear = False
        measured = elapsed(entry)
        cap = entry["reserved_gpu_seconds"]
        crash = status == "reconciled_conservative"
        if not clear or measured is None or measured > cap:
            status = FROZEN
            note = "overdue or exit unverified: " + note
        actual = cap if crash and status != FROZEN else measured
        entry.update(status=status, actual_gpu_seconds=actual,
                     actual_gpuh=None if actual is None else round(actual / 3600, 6),
                     ended_at_utc=utc() if status != FROZEN else None,
                     reconciled_from_crash=crash, settlement_note=note)

    def _recover(self, data):
        for e in data["entries"]:
            if e["status"] not in ACTIVE:
                continue
            if e["boot_id"] == BOOT and alive(e["supervisor_pid"], e["proc_start_time"]):
                measured = elapsed(e)
                if measured is not None and measured <= e["reserved_gpu_seconds"]:
                    continue
                e.update(status=FROZEN, actual_gpu_seconds=measured,
                         actual_gpuh=None if measured is None else round(measured / 3600, 6),
                         settlement_note="live overrun or invalid clock")
            else:
                _reap_tracked_orphans(e)
                self._finish(e, "reconciled_conservative", "lost supervisor")

    def reserve(self, run_id, arm, cards, amount=None):
        n = len(cards)
        if n not in (1, 2) or len({c.uuid for c in cards}) != n:
            raise Blocked("invalid devices")
        with self.transaction() as data:
            self._recover(data)
            rows = data["entries"]
            batch = [e for e in rows if e["batch_id"] == BATCH]
            remaining = CAPS[arm] - charge(e for e in batch if e["arm"] == arm)
            amount = remaining if amount is None else seconds(amount)
            if any(e["status"] == FROZEN for e in rows):
                error = "frozen_unverified"
            elif amount < n * 120 or amount > remaining:
                error = "arm cap or insufficient recovery window"
            elif amount + charge(batch) > BATCH_CAP or amount + charge(rows) > data["budget_gpu_seconds"]:
                error = "batch or global cap"
            elif any(e["status"] in ACTIVE for e in batch):
                error = "probe already active"
            else:
                start = proc_start(os.getpid())
                entry = dict(run_id=run_id, batch_id=BATCH, attempt_id=uuid4().hex, arm=arm,
                             status="reserved", gpu_ids=[c.index for c in cards],
                             gpu_uuids=[c.uuid for c in cards], num_gpus=n,
                             reserved_gpu_seconds=amount, reserved_gpuh=round(amount / 3600, 6),
                             actual_gpu_seconds=None, actual_gpuh=None, started_at_utc=utc(),
                             started_boottime_ns=clock(), ended_at_utc=None, boot_id=BOOT,
                             supervisor_pid=os.getpid(), proc_start_time=start, supervisor_start_time=start,
                             worker_pgid=None, tracked_pids=[], reconciled_from_crash=False,
                             settlement_note="")
                rows.append(entry)
                return entry
        # Commit any crash reconciliation even when this new reservation is denied.
        raise Blocked(error)

    def update(self, attempt, workers, *, pgid=None, status=None, note=""):
        with self.transaction(heartbeat=status is None) as data:
            e = next(e for e in data["entries"] if e["attempt_id"] == attempt)
            if e["status"] not in ACTIVE:
                return e
            if (e["boot_id"], e["supervisor_pid"], e["proc_start_time"]) != (
                    BOOT, os.getpid(), proc_start(os.getpid())):
                raise Blocked("supervisor identity mismatch")
            if pgid is not None:
                if e["status"] != "reserved" or not workers.get(pgid):
                    raise Blocked("invalid worker transition")
                e.update(worker_pgid=pgid, status="running")
            known = {(p["pid"], p["proc_start_time"]) for p in e["tracked_pids"]}
            for pid, start in workers.items():
                if (pid, start) not in known:
                    e["tracked_pids"].append(dict(pid=pid, proc_start_time=start,
                                                  role="orchestrator" if pid == e["worker_pgid"] else "worker"))
            e["heartbeat_at_utc"] = utc()
            if status:
                if status not in {"aborted", "completed", "circuit_broken"}:
                    raise Blocked("invalid terminal status")
                self._finish(e, status, note)
            return e
