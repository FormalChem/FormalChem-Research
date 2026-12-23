"""NVML via read-only nvidia-smi queries. No user or PID is exempt by default."""

from contextlib import contextmanager, ExitStack
import csv
from dataclasses import dataclass, field
import fcntl
import re
import subprocess


@dataclass
class Card:
    index: int
    uuid: str
    used: int
    total: int
    utilization: int
    compute: set[int] = field(default_factory=set)

    @property
    def idle(self):
        # Small graphics-only allocations (e.g. Xorg) aren't compute clients.
        return not self.compute and self.used <= 500 and self.utilization <= 5


def smi(*args):
    return subprocess.run(["/usr/bin/nvidia-smi", *args], check=True, text=True,
                          capture_output=True, timeout=3).stdout


def query(fields):
    return csv.reader(smi("--query-" + fields, "--format=csv,noheader,nounits").splitlines(),
                      skipinitialspace=True)


def inventory():
    cards = {}
    for index, uuid, used, total, util in query("gpu=index,uuid,memory.used,memory.total,utilization.gpu"):
        if uuid in cards or not re.fullmatch(r"GPU-[a-fA-F0-9-]{36}", uuid):
            raise RuntimeError("invalid GPU UUID")
        cards[uuid] = Card(int(index), uuid, int(used), int(total), int(util))
    if not cards:
        raise RuntimeError("no GPU inventory")
    for uuid, pid, _ in query("compute-apps=gpu_uuid,pid,used_memory"):
        cards[uuid].compute.add(int(pid))
    return cards


def foreign(cards, uuids, owned):
    return set().union(*(cards[u].compute for u in uuids)) - set(owned)


def released(uuids):
    cards = inventory()
    return all(not cards[u].compute and cards[u].used <= 500 for u in uuids)


@contextmanager
def acquire(directory, uuids):
    """Caller supplies UUIDs cleared for reservation. Never infer permission from idle."""
    if not 1 <= len(uuids) <= 2 or len(set(uuids)) != len(uuids):
        raise ValueError("expected one or two distinct UUIDs")
    cards = inventory()
    directory.mkdir(parents=True, exist_ok=True)
    with ExitStack() as locks:
        for uid in sorted(uuids):
            if not cards[uid].idle:
                raise RuntimeError(f"busy GPU {uid}")
            lock = locks.enter_context((directory / f"{uid}.lock").open("a"))
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        cards = inventory()
        if not all(cards[uid].idle for uid in uuids):
            raise RuntimeError("GPU no longer idle after locking")
        yield [cards[uid] for uid in uuids]
