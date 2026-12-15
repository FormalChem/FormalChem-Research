"""Replay the single source file in an otherwise empty directory, with Python isolated."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from time import monotonic

ROOT=Path(__file__).resolve().parent
ENTRY='verify_d3_quartic_zero_gap.py'


def process_tree(pid):
    pending=[pid];seen=set();rss=threads=0
    while pending:
        p=pending.pop()
        if p in seen:continue
        seen.add(p)
        directory=Path('/proc')/str(p)
        try:
            status=dict(line.split(':',1) for line in (directory/'status').read_text().splitlines())
            rss+=int(status.get('VmRSS','0').split()[0])
            threads+=int(status['Threads'])
            for task in (directory/'task').iterdir():
                pending.extend(map(int,(task/'children').read_text().split()))
        except (FileNotFoundError,ProcessLookupError):
            continue
    return rss,threads


def main():
    with tempfile.TemporaryDirectory(dir=ROOT) as d:
        tmp=Path(d);shutil.copyfile(ROOT/ENTRY,tmp/ENTRY)
        assert [p.name for p in tmp.iterdir()]==[ENTRY]
        env={**os.environ,'OMP_NUM_THREADS':'1','OPENBLAS_NUM_THREADS':'1','TMPDIR':d,
             'PYTHONDONTWRITEBYTECODE':'1','PYTHONPATH':''}
        started=monotonic();peak=thread_peak=0
        with subprocess.Popen([sys.executable,'-B','-I',str(tmp/ENTRY)],cwd=tmp,env=env) as child:
            while child.poll() is None:
                rss,threads=process_tree(child.pid)
                peak=max(peak,rss);thread_peak=max(thread_peak,threads)
                try:child.wait(timeout=0.5)
                except subprocess.TimeoutExpired:pass
            rc=child.returncode
        data=json.loads((tmp/'FINDINGS_R5.json').read_text())
        audit=dict(command='OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 nice -n 10 python3 -B audit_isolated.py',
                   child_command='python3 -B -I '+ENTRY,initial_files=[ENTRY],exit_code=rc,
                   elapsed_seconds=round(monotonic()-started,3),sampled_sum_peak_rss_kib=peak,
                   sampled_peak_process_tree_threads=thread_peak,resource_sample_seconds=0.5)
        data['isolated_replay']=audit
        success=(rc==0 and data.get('full_quarter_plane_all_n_verified') is True and data.get('status')=='proved')
        if not success:
            dest=ROOT/'isolated_incomplete.json'
            dest.write_text(json.dumps(data,indent=2)+'\n')
            print(json.dumps(audit),flush=True)
            return rc or 2
        (tmp/'FINDINGS_R5.json').write_text(json.dumps(data,indent=2)+'\n')
        with (tmp/'verify_d3_quartic_zero_gap.log').open('a') as out:print(json.dumps(audit),file=out)
        for name in ('FINDINGS_R5.json','verify_d3_quartic_zero_gap.log'):
            (tmp/name).replace(ROOT/name)
        print(json.dumps(audit),flush=True)
        return 0


if __name__=='__main__':sys.exit(main())
