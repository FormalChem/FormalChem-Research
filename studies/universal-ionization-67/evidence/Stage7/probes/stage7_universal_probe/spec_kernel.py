"""Run from this directory with PYTHONDONTWRITEBYTECODE=1 python3 -B spec_kernel.py.
No Lake updates, output modules or new locks in the checkout. All Lean work is temporary.
"""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
import fcntl
import json
import os
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
W = HERE.parents[1]
ROOT = W.parents[2]
UNIV = W / 'lean/W4Ionization/Universal'
os.environ['PATH'] = str(Path.home() / '.elan/bin') + ':' + os.environ['PATH']
LEAN = subprocess.check_output(['elan', 'which', 'lean'], cwd=ROOT, text=True).strip()
VERSION = subprocess.check_output([LEAN, '--version'], text=True).strip()
GIT = Path(subprocess.check_output(['git','rev-parse','--path-format=absolute','--git-common-dir'],
                                   cwd=ROOT, text=True).strip()).parent
LAKE = next(x for x in (ROOT, GIT) if
            (x/'.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean').is_file() and
            all((x/f).read_bytes()==(ROOT/f).read_bytes() for f in
                ('lean-toolchain','lakefile.toml','lake-manifest.json')))
LIBS = [W/'.build', LAKE/'.lake/build/lib/lean', *sorted((LAKE/'.lake/packages').glob('*/.lake/build/lib/lean'))]
sys.path.insert(0, str(W / 'scripts'))
import emit_cert_s445 as emit


@contextmanager
def slot():
    """Respect build_queue.sh slot pool using existing read-only lock descriptors."""
    cpus = sorted(os.sched_getaffinity(0))
    while True:
        for i in range(8):
            with (GIT/f'.lake/build-slots/slot-{i}.lock').open('rb') as lock:
                try:
                    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError:
                    continue
                yield ','.join(str(cpus[(4*i+j) % len(cpus)]) for j in range(2))
                return
        time.sleep(.2)


def bench(tmp, name, code, *, stdin=False, olean=False, pure=False):
    env = dict(os.environ, LEAN_NUM_THREADS='2', TMPDIR=str(tmp),
               LEAN_PATH='' if pure else os.pathsep.join(map(str, [tmp]+LIBS)))
    source = tmp/(name+'.lean')
    if not stdin:
        source.write_text(code)
    args = [LEAN, '-j2', '-s65536'] + (['-o',name+'.olean'] if olean else [])
    args += ['--stdin'] if stdin else [source.name]
    peaks = {'VmHWM':0, 'RssAnon':0}
    with slot() as cpus, (tmp/(name+'.log')).open('w+') as log:
        t0 = time.perf_counter_ns()
        with subprocess.Popen(['taskset','-c',cpus,'nice','-n','10',*args], cwd=tmp, env=env,
                              stdin=subprocess.PIPE if stdin else subprocess.DEVNULL,
                              stdout=log, stderr=subprocess.STDOUT, text=True) as proc:
            if stdin:
                proc.stdin.write(code)
                proc.stdin.close()
            status = Path(f'/proc/{proc.pid}/status')
            while True:
                try:
                    for key, value in re.findall(r'^(RssAnon|VmHWM):\s+(\d+)',status.read_text(),re.M):
                        peaks[key] = max(peaks[key],int(value))
                except (FileNotFoundError,ProcessLookupError):
                    pass
                try:
                    proc.wait(timeout=.01)
                    break
                except subprocess.TimeoutExpired:
                    pass
        ns = time.perf_counter_ns()-t0
        log.seek(0)
        out = log.read()
    row = dict(module=name,wall_ns=ns,exit=proc.returncode,lines=len(code.splitlines()),**peaks)
    print(row,flush=True)
    if out:
        print(out[:11000 if proc.returncode else 3000],flush=True)
    if proc.returncode:
        raise RuntimeError(name)
    if out.strip():
        row['output']=out.strip()
    return row


def wave_modules():
    from candidate import TERMS, KAPPA
    k = F(KAPPA)
    s = F(89,20)
    terms = [(l,F(r),F(f),F(w)) for l,r,f,w in TERMS]
    waves = [(0,2*s,0,F(1,2)),(0,2*(s-1),0,-k/2)]
    for l in (1,2,3):
        waves.extend([(l,2*l,0,F(1,2)),(l,2*s+2*l,0,F(1,2))])
    waves.extend((l,r+s-1,f,-w) for l,r,f,w in terms)
    curvature = [sum(abs(c)*(r+abs(f))**2 for _,r,f,c in waves if (r>=emit.FAST_RATE)==fast)
                 for fast in (False,True)]
    total = sum(abs(c) for _,_,_,c in waves)
    path = emit.propose_path(waves,k,curvature,total)
    rat = emit.rat
    header = '\nnamespace W4Ionization.Universal.Probe\nset_option maxRecDepth 30000\nset_option maxHeartbeats 0\n'
    end = '\nend W4Ionization.Universal.Probe\n'
    def section(name, start, stop):
        text = (UNIV/(name+'.lean')).read_text()
        return text[text.index(start):text.index(stop)].replace('94807/100000',rat(k))
    base = 'import W4Ionization.Universal.FourChannelArith\n'+header
    base += 'def dictionaryS445 : List FourTerm := [\n'+',\n'.join(map(emit.lean_term,terms))+']\n'
    base += 'def entriesS445 : List FourChannel.Entry := [\n'+',\n'.join(map(emit.lean_entry,waves))+']\n'
    base += f'def curvatureS445 : ℚ × ℚ := ({rat(curvature[0])}, {rat(curvature[1])})\n'
    base += f'def absWeightS445 : ℚ := {rat(total)}\n'
    base += section('CertS445Base','theorem entriesS445_valid','end W4Ionization.Universal')+end
    parts = {}
    paths = []
    state = '0 0 none'
    count = 10
    for i in range(count):
        lo,hi = i*len(path)//count,(i+1)*len(path)//count
        _,row,radius = path[hi-1]
        nxt = f'({rat(radius)}) ({rat(hi*emit.INCREMENT)}) (some {row})'
        final = f'(waveEnd {nxt})' if i+1<count else '(fun a _ _ => decide (a = 3))'
        p = f'pathS445_{i+1}'
        steps = ',\n'.join(f'({jump}, {packed})' for jump,packed,_ in path[lo:hi])
        parts[f'WavePart{i+1}'] = 'import WaveBase\n'+header+f"""
def {p} : List WaveStep := [
{steps}]
theorem {p}_ok :
  FourChannel.checkWavePath ({rat(k)}) absWeightS445 curvatureS445 entriesS445 {final}
    {state} {p} = true := by decide +kernel
"""+end
        paths.append(p)
        state = nxt
    main = ''.join(f'import {m}\n' for m in parts)
    main += section('CertS445','import W4Ionization.Universal.FourChannelLower','namespace W4Ionization.Universal')
    main += header+'open scoped ENNReal\n'
    expr,proof = paths[-1],paths[-1]+'_ok'
    for p in reversed(paths[:-1]):
        expr = f'{p} ++ ({expr})'
        proof = f'FourChannel.checkWavePath_append {p}_ok\n    ({proof})'
    main += f'private def pathS445 : List WaveStep := {expr}\n'
    main += section('CertS445','private theorem gridS445_pass','  exact FourChannel.checkWavePath_append')
    main += '  exact '+proof+'\n'
    main += section('CertS445','def certS445','theorem fermion_ionization_s445_Z1_of_beta3D')
    main += '#print axioms check_s445\n#print axioms residual_s445_nonneg\n#print axioms beta3D_s445_ge\n'+end
    return base,parts,main,dict(terms=len(terms),waves=len(waves),rotations=len(waves)*6,
                                 cells=len(path),transitions=len(waves)*len(path),kappa=rat(k))


def wave_bench(tmp):
    base,parts,main,data = wave_modules()
    print(data, flush=True)
    start = time.perf_counter_ns()
    rows = [bench(tmp,'WaveBase',base,olean=True)]
    with ThreadPoolExecutor(3) as pool:
        rows += list(pool.map(lambda key: bench(tmp,key,parts[key],olean=True),parts))
    rows.append(bench(tmp,'WaveJoin',main,olean=True))
    data.update(wall_ns=time.perf_counter_ns()-start,modules=rows)
    return data


def save(key, result):
    # Write one collection after the temporary workspace has been removed.
    dest = HERE/'spec_summary.json'
    obj = json.loads(dest.read_text()) if dest.exists() else {}
    obj.update(probe='Probe-7B2-Sublinear-Spec', lean=VERSION,
               baseline=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
               measurement='wall_ns per Lean invocation includes process startup and exit, excludes lock wait. '
               'VmHWM and RssAnon in KiB are per-process observed maxima from Linux /proc/pid/status '
               'at approximately 10 ms intervals. Wave group elapsed includes slot waits, excludes generation. '
               'Three concurrent workers for the ten wave parts.')
    obj[key]=result
    raw=json.dumps(obj,indent=2,ensure_ascii=False)+'\n'
    if re.search(r'/(?:home|mnt|Users)/',raw):
        raise ValueError('non-portable output')
    dest.write_text(raw)


if __name__ == '__main__':
    with TemporaryDirectory(dir='/tmp') as d:
        result = wave_bench(Path(d))
        from spec_uniform import linked
        proof = linked(Path(d))
    save('wave',result)
    save('calibrated',proof)
