"""Run a single kernel compiler and observe its process tree on Linux."""
import json, os, re, subprocess, sys, time
from pathlib import Path

def sample(root):
    todo=[root]
    seen=set()
    while todo:
        pid=todo.pop()
        if pid in seen: continue
        seen.add(pid)
        d=Path('/proc')/str(pid)
        try:
            st=dict(line.split(':',1) for line in (d/'status').read_text().splitlines() if ':' in line)
            for task in (d/'task').iterdir():
                try: todo.extend(map(int,(task/'children').read_text().split()))
                except (FileNotFoundError, ProcessLookupError): pass
            yield pid,st.get('Name','').strip(),int(st.get('RssAnon','0').split()[0]),int(st.get('VmRSS','0').split()[0])
        except (FileNotFoundError, ProcessLookupError): pass

def run(name):
    out=Path('.work')/name
    cmd=['/usr/bin/time','-v','lake','env','lean','-DwarningAsError=true','-o',str(out)+'.olean',str(out)+'.lean']
    start=time.monotonic()
    with out.with_suffix('.log').open('w') as f:
        p=subprocess.Popen(cmd,stdout=f,stderr=subprocess.STDOUT,env=dict(os.environ,LC_ALL='C'))
        peak=high=points=0
        while p.poll() is None:
            for pid,proc,anon,rss in sample(p.pid):
                if proc=='lean':
                    points+=1
                    peak=max(peak,anon)
                    high=max(high,rss)
                    if anon>3600*1024: os.kill(pid,15)
            time.sleep(.01)
    elapsed=time.monotonic()-start
    s=out.with_suffix('.log').read_text()
    print(s[:1600],flush=True)
    if p.returncode: raise SystemExit(p.returncode)
    def val(k):
        return next(l.rsplit(' ',1)[1] for l in s.splitlines() if k in l)
    sec=sum(float(v)*60**i for i,v in enumerate(reversed(val('Elapsed (wall clock)').split(':'))))
    result=dict(command=' '.join(cmd),status=p.returncode,wall_s=sec,monitor_wall_s=round(elapsed,4),
                user_s=float(val('User time')),sys_s=float(val('System time')),gnu_max_rss_KiB=int(val('Maximum resident')),
                lean_peak_sampled_RssAnon_KiB=peak,lean_peak_sampled_VmRSS_KiB=high,observations=points,
                requested_sleep_ms=10,source_bytes=out.with_suffix('.lean').stat().st_size,
                olean_bytes=out.with_suffix('.olean').stat().st_size,
                axioms=[x for x in s.splitlines() if 'axioms' in x])
    out.with_suffix('.time.json').write_text(json.dumps(result,allow_nan=False,indent=2)+'\n')
    print(result,flush=True)
if __name__=='__main__': run(sys.argv[1])
