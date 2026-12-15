"""Measure isolated Lean kernel arithmetic or type-check stdin at this checkout."""
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys
import time
import fcntl

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]
ROOT = BASE.parents[2]
sys.path.insert(0, str(BASE / 'scripts'))
from audit_all_w4 import workspace

TOOLCHAIN = (ROOT/'lean-toolchain').read_text().strip().replace('/','--').replace(':','---')
LEAN = Path.home()/'.elan/toolchains'/TOOLCHAIN/'bin/lean'


@contextmanager
def slot(shared):
    cpus=sorted(os.sched_getaffinity(0))
    for i in range(8):
        lock=shared/'.lake/build-slots'/f'slot-{i}.lock'
        if not lock.is_file():
            continue
        with lock.open('r') as fp:
            try:
                fcntl.flock(fp,fcntl.LOCK_EX|fcntl.LOCK_NB)
            except BlockingIOError:
                continue
            yield ['taskset','-c',','.join(str(cpus[(2*i+j)%len(cpus)]) for j in range(2)),
                   'nice','-n','10',str(LEAN),'-j1']
            return
    raise RuntimeError('No free build slot')


def check_stdin(src):
    shared=workspace()
    libs=[BASE/'.build',*sorted((shared/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    with slot(shared) as command:
        p=subprocess.run(command+['--stdin'],cwd=ROOT,input=src,text=True,capture_output=True,
            env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs))),timeout=240)
    if p.returncode:
        print(p.stderr,p.stdout[-5500:])
        for idx in re.findall(r':(\d+):\d+: error',p.stdout):
            print(src.splitlines()[int(idx)-1])
        p.check_returncode()
    return p.stdout


def bench(name,src):
    assert src.startswith('prelude\nimport Init\n')
    shared=workspace()
    version=subprocess.check_output([LEAN,'--version'],text=True).strip()
    assert 'version 4.34.1,' in version
    with slot(shared) as command, TemporaryDirectory(dir='/tmp') as tmp:
        (Path(tmp)/(name+'.lean')).write_text(src)
        timer=Path(tmp)/'time.txt'
        peak=dict(VmHWM=0,RssAnon=0)
        with (Path(tmp)/'lean.log').open('w+') as log:
            proc=subprocess.Popen(['/usr/bin/time','-v','-o',timer,*command,name+'.lean'],
                cwd=tmp, env=dict(os.environ,LC_ALL='C',LEAN_PATH=''),stdout=log,stderr=log)
            children=Path(f'/proc/{proc.pid}/task/{proc.pid}/children')
            start=time.monotonic()
            while proc.poll() is None:
                try:
                    for pid in children.read_text().split():
                        status=Path(f'/proc/{pid}/status').read_text()
                        for k,v in re.findall(r'^(VmHWM|RssAnon):\s+(\d+)',status,re.M):
                            peak[k]=max(peak[k],int(v))
                        if (time.monotonic()-start>100 or peak['RssAnon']>5*1024**2) and status.startswith('Name:\tlean\n'):
                            os.kill(int(pid),15)
                except (FileNotFoundError,ProcessLookupError):
                    pass
                time.sleep(.01)
            log.seek(0)
            out=log.read()
        times=timer.read_text()
    print(name,peak,out[:1200],flush=True)
    if proc.returncode:
        raise RuntimeError(times)
    def value(label):
        return re.search(label+r'.*?: ([0-9.:]+)\n',times)[1]
    u=float(value('User time'))
    s=float(value('System time'))
    wall=sum(float(val)*60**i for i,val in enumerate(reversed(value('Elapsed').split(':'))))
    assert min(peak.values())>0
    assert 'does not depend on any axioms' in out and 'depends on axioms:' not in out
    return dict(lean=version,wall_s=wall,user_s=u,system_s=s,cpu_s=round(u+s,3),
                time_max_RSS_KiB=int(value('Maximum resident set size')),
                proc_sample_KiB=peak,interval_ms=10,axioms=[],stdout=out.strip(),source_bytes=len(src.encode()),
                command='/usr/bin/time -v taskset -c <slot> nice -n 10 lean -j1 '+name+'.lean',
                exit_code=proc.returncode)
