"""Stop a Linux build before its process tree reaches 8 GiB of resident memory."""
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

LIMIT = int(os.environ.get("ALLN_RSS_LIMIT_MIB", "7600")) * 1024 * 1024

def resident_memory(pid):
    processes = [pid]
    pages = 0
    for member in processes:
        proc = Path('/proc') / str(member)
        try:
            for thread in (proc / 'task').iterdir():
                try:
                    members = (thread / 'children').read_text().split()
                except (FileNotFoundError, ProcessLookupError):
                    continue
                for value in members:
                    pid = int(value)
                    if pid not in processes:
                        processes.append(pid)
            pages += int((proc / 'statm').read_text().split()[1])
        except (FileNotFoundError, ProcessLookupError, IndexError):
            continue
    return pages * os.sysconf('SC_PAGE_SIZE'), processes

def main():
    child = subprocess.Popen(sys.argv[1:])
    other_roots = [int(p) for p in os.environ.get('ALLN_OTHER_BUILD_PIDS','').split()]
    peak = 0
    peak_total = 0
    while child.poll() is None:
        rss, processes = resident_memory(child.pid)
        overall = rss + sum(resident_memory(p)[0] for p in other_roots)
        peak = max(peak, rss)
        peak_total = max(peak_total, overall)
        if rss > LIMIT or overall > 8050 * 1024 * 1024:
            print(f'RSS {rss // 2**20} MiB (task total {overall // 2**20} MiB); stopping build', flush=True)
            for pid in reversed(processes):
                try:
                    os.kill(pid, signal.SIGINT)
                except ProcessLookupError:
                    pass
            break
        time.sleep(0.04)
    status = child.wait()
    path = Path(__file__).resolve().parent / '.olean_alln' / 'rss-profile.tsv'
    with path.open('a') as out:
        out.write(f'{sys.argv[-1]}\t{peak / 2**20:.1f}\t{peak_total / 2**20:.1f}\t{status}\n')
    return status

if __name__ == '__main__':
    sys.exit(main())
