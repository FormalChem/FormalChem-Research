"""Measure the Lean verifier and its Lake launcher separately throughout the official audit."""
import os
from pathlib import Path
import signal
import subprocess
import sys
import time


def sample(root):
    global pinned
    ids=[root];seen={root}
    total=0;lean=0;lake=0
    for pid in ids:
        proc=Path('/proc')/str(pid)
        try:
            rss=int((proc/'statm').read_text().split()[1])*PAGE_KIB
            name=(proc/'comm').read_text().strip()
            total+=rss
            if name=='lean':
                lean=max(lean,rss)
                if not pinned and os.environ.get('BOX_PARALLEL_JOB'):
                    from parallel_queue import pin_current_scope
                    pin_current_scope(pid)
                    pinned=True
            if name=='lake':lake=max(lake,rss)
            for children in (proc/'task').glob('*/children'):
                for child in map(int,children.read_text().split()):
                    if child not in seen:
                        seen.add(child);ids.append(child)
        except (FileNotFoundError,ProcessLookupError,IndexError):
            continue
    return total,lean,lake


pinned=False
PAGE_KIB=os.sysconf('SC_PAGE_SIZE')//1024
if __name__=='__main__':
    proc=subprocess.Popen(sys.argv[1:],start_new_session=True);peaks=[0,0,0]
    while proc.poll() is None:
        record=sample(proc.pid);peaks=list(map(max,peaks,record))
        if record[0]>6528*1024 or record[1]>6080*1024:
            print(f'audit RSS stop: process_tree_KiB={record[0]} lean_KiB={record[1]}',flush=True)
            try:os.killpg(proc.pid,signal.SIGKILL)
            except ProcessLookupError:pass
            break
        time.sleep(0.025)
    status=proc.wait()
    print(f'audit_process_tree_peak_KiB={peaks[0]} lean_peak_KiB={peaks[1]} lake_peak_KiB={peaks[2]} exit={status}',flush=True)
    sys.exit(status if status>=0 else 128-status)
