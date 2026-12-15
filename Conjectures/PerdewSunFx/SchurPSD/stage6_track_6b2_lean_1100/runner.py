"""Kernel-only builds and origin checks. Run from the Git root."""
import json, os, re, signal, subprocess, sys, time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

T = Path(__file__).resolve().parent.relative_to(Path.cwd().resolve())
B = T.parent
W = T/'.work'
W.mkdir(exist_ok=True)
NS = 'PerdewSunSchurPSD6Cert'
LIB = Path('.lake/build/lib/lean')
OUT = LIB/NS
OUT.mkdir(parents=True, exist_ok=True)
P = T/'probe'
F = B/'stage5_track_5c_lean_1100'
PROBE = B/'stage6_probe_6b0_lean_compact_cert'
sys.path.insert(0, str(PROBE))
from measure import sample
sys.path.pop(0)
os.environ.update(TMPDIR=str(W.resolve()), CRNT_BUILD_SLOTS='8', CRNT_LAKE_JOBS='1',
    CRNT_LEAN_THREADS='2', OMP_NUM_THREADS='2', OPENBLAS_NUM_THREADS='2',
    MKL_NUM_THREADS='2', PYTHONDONTWRITEBYTECODE='1', LC_ALL='C')
sys.path.insert(0, str(F/'cover'))
from witness import Engine, Q, F as Fraction, up, candidate
tiers = {'T1A':('1.0999',6,'10999/10000','11/10'),
         'T1B':('1.0999',8,'10999/10000','11/10'),
         'T2':('1.105',6,'110495/100000','1105/1000'),
         'T3':('1.115',6,'11149/10000','1115/1000')}

def write(path,obj):
    path.write_text(json.dumps(obj,allow_nan=False,ensure_ascii=False,indent=2)+'\n')

def load(path):
    return json.loads(path.read_text(),parse_constant=lambda x: (_ for _ in ()).throw(ValueError(x)))

def run(key,cmd,limit=1750):
    log = W/(key+'.log')
    started = time.monotonic()
    peak = samples = 0
    first = last = stop = None
    with log.open('w') as out:
        p = subprocess.Popen(cmd,stdout=out,stderr=subprocess.STDOUT)
        while p.poll() is None:
            for pid,name,anon,_ in sample(p.pid):
                if name != 'lean' or not anon:
                    continue
                now = time.monotonic()
                first = first or now
                last = now
                peak = max(peak,anon)
                samples += 1
                if anon >= 3980*1024 or now-started > limit:
                    stop = 'rss_guard' if anon >= 3980*1024 else 'time_guard'
                    try: os.kill(pid,signal.SIGTERM)
                    except ProcessLookupError: pass
            time.sleep(.015)
    end = time.monotonic()
    raw = log.read_text()
    slot = re.search(r'acquired slot=(\d+)',raw)
    info = dict(exit=p.returncode,wall_s=round(end-started,6),RssAnon_bytes=peak*1024,
                observations=samples,guard=stop,slot=int(slot[1]) if slot else None)
    write(W/(key+'.clock'),[started,first,last,end])
    if p.returncode:
        print(key,raw[:1300],flush=True)
    print(key,info,flush=True)
    return info

def names(src):
    scope = []
    out = []
    for line in src.read_text().splitlines():
        m = re.match(r'namespace (\S+)',line)
        if m: scope.append(m[1])
        if line.startswith('end ') and scope: scope.pop()
        m = re.match(r'(?:theorem|lemma) (\S+)',line)
        if m: out.append('.'.join(scope+[m[1]]))
    return out

def build(name,src=None,limit=1750):
    src = src or P/(name+'.lean')
    out = OUT/(name+'.olean')
    cmd = ['./scripts/build_queue.sh','lake','env','lean','-DwarningAsError=true','-o',str(out),str(src)]
    info = run(name,cmd,limit)
    info.update(module=name,source_bytes=src.stat().st_size,public_theorems=len(names(src)),
                olean_bytes=out.stat().st_size if info['exit']==0 else None)
    write(W/(name+'.json'),info)
    return info

def audit(name,src=None,pure=False):
    src = src or P/(name+'.lean')
    ns = names(src)
    rows = []
    for i in range(0,len(ns),32):
        key = name+'.audit'+str(i)
        batch = ns[i:i+32]
        info = run(key,['./scripts/verify_axioms.sh',NS+'.'+name,*batch])
        raw = (W/(key+'.log')).read_text()
        matches = re.findall(r'^\[verify_axioms\] (\S+): axioms=\[(.*?)\]$',raw,re.M)
        axs = sorted({a for _,s in matches for a in s.split(', ') if a})
        good = (not info['exit'] and [n for n,_ in matches]==batch and
                set(axs) <= ({'propext'} if pure else {'propext','Classical.choice','Quot.sound'}))
        rows.append(dict(**info,checked=len(matches),axioms=axs,passed=good))
    write(W/(name+'.audit.json'),rows)
    return rows

def proto():
    mods = ['Witness','Exp','Core','Jet','Bernstein','TailData','Taylor','ExpReal',
            'BernsteinReal','JetReal','Tail','Edge','Soundness']
    ready = {}
    start = time.monotonic()
    with ThreadPoolExecutor(5) as pool:
        for mod in mods:
            name = 'M1Int'+mod
            text = (F/'proto'/(name+'.lean')).read_text()
            text = text.replace('WP-5C', 'Stage 5 Hermite')
            deps = [ready[m] for m in re.findall(r'^import (M1Int\w+)',text,re.M)]
            text = re.sub(r'^import (M1Int\w+)',r'import '+NS+r'.\1',text,flags=re.M)
            text = text.replace('PerdewSunSchurPSD.',NS+'.').replace(NS+'.M1MellinCertDataAPI','PerdewSunSchurPSD.M1MellinCertDataAPI')
            text = text.replace('namespace '+NS+'.HermiteTaylor','open PerdewSunSchurPSD\nnamespace '+NS+'.HermiteTaylor')
            text = text.replace('partial orders','derivative orders').replace('a constant times','a multiple of')
            if mod=='Core': text=text.split('/-- Self-test:')[0]+'end '+NS+'.M1IntCore\n'
            (P/(name+'.lean')).write_text(text)
            def go(n,ds):
                if not all(d.result() for d in ds): return False
                return not build(n)['exit']
            ready[name]=pool.submit(go,name,deps)
        ok=all(v.result() for v in ready.values())
    write(W/'proto.json',dict(modules=list(ready),wall_s=round(time.monotonic()-start,6),passed=ok))
    if not ok: sys.exit(1)

if __name__=='__main__':
    if sys.argv[1]=='proto': proto()
    else:
        with ThreadPoolExecutor(8) as pool:
            results=list(pool.map(build,sys.argv[1:]))
            sys.exit(int(any(x['exit'] for x in results)))
