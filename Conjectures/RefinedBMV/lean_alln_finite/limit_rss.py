"""Measure the queued process tree and stop it before the task's RSS ceiling."""
import os
from pathlib import Path
import signal
import subprocess
import sys
import time


def tree_rss_kib(root_pid):
    pending = [root_pid]
    seen = {root_pid}
    pages = 0
    for pid in pending:
        proc = Path("/proc") / str(pid)
        try:
            pages += int((proc / "statm").read_text().split()[1])
            for children in (proc / "task").glob("*/children"):
                for child in map(int, children.read_text().split()):
                    if child not in seen:
                        seen.add(child)
                        pending.append(child)
        except (IndexError, FileNotFoundError, ProcessLookupError):
            continue
    return pages * os.sysconf("SC_PAGE_SIZE") // 1024


def main():
    limit = int(sys.argv[1]) * 1024
    process = subprocess.Popen(sys.argv[2:], start_new_session=True)
    peak = 0
    while process.poll() is None:
        rss = tree_rss_kib(process.pid)
        peak = max(peak, rss)
        if rss > limit:
            print(f"RSS stop: {rss} KiB", flush=True)
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            break
        time.sleep(0.025)
    status = process.wait()
    print(f"process_tree_sample_peak_KiB={peak} exit={status}", flush=True)
    return status if status >= 0 else 128 - status


if __name__ == "__main__":
    sys.exit(main())
