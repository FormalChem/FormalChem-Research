#!/usr/bin/env python3
"""Replay the nine exact certificates and check coverage of every order and every spectrum."""
from concurrent.futures import ProcessPoolExecutor
import json
import os
from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
from time import monotonic

import algebra
import circuits
import uniform
from affine import border, charts, pilot

ROOT=Path(__file__).resolve().parent
N=64
COMMAND='OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 nice -n 10 python3 -B verify_d3_quartic_zero_gap.py'


def require(condition,message):
    if not condition:
        raise ArithmeticError(message)


def atomic_result(result):
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        path=Path(tmp)/'result.json'
        path.write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
        path.replace(ROOT/'FINDINGS_R5.json')


def circuit_data():
    powers={p for p,s in border()}
    targets={p for p,g,r in circuits.PAIRS}
    exceptional={tuple(map(int,s)) for s in (*targets,*circuits.POS)}
    require({p for p in powers if 0 not in p}==exceptional,'unaccounted interior monomial')
    require(all(r>0 and g not in targets and tuple(map(int,g)) in powers for p,g,r in circuits.PAIRS),
            'invalid donor')
    require(circuits.weights_ok(circuits.PAIRS),'insufficient donor budget')
    amounts={('113','212'):Q(1,16),('113','014'):Q(1),
             ('122','212'):Q(15,16),('122','032'):Q(1),
             ('131','221'):Q(1),('131','041'):Q(1)}
    data=[]
    used={}
    for p in sorted(targets):
        (g,r),(h,s)=[(g,r) for t,g,r in circuits.PAIRS if t==p]
        a,b=amounts[p,g],amounts[p,h]
        require(a>0 and b>0 and r*s<=4*a*b,'invalid AM-GM comparison')
        used[g]=used.get(g,0)+a;used[h]=used.get(h,0)+b
        data.append(dict(target=circuits.power(p),donors=[circuits.power(g),circuits.power(h)],
                         pair_bounds=[str(r),str(s)],allocated=[str(a),str(b)],
                         squared_bound=str(r*s),squared_available=str(4*a*b)))
    require(all(v<=1 for v in used.values()),'positive monomial spent more than once')
    return data


def finite_replay(rows,starts):
    prefix={}
    for key,chart in rows.items():
        stop=starts[key][1]-1
        rr=circuits.bridge(chart,1,stop)
        require([r['n'] for r in rr]==list(range(1,stop+1)),'gap in fixed orders')
        require(all(r['passed'] and r['positive']>0 and
                    r['positive']+r['zero']==r['shape'][0]*r['shape'][1] for r in rr),
                ('finite certificate failed',key,[r for r in rr if not r['passed']]))
        prefix[key]=rr
    return prefix


def continuum_replay():
    from continuum_plane import plane_rows,verify_plane_row
    from cycle_audit import plane_charts
    checked={}
    for pi,mon,f in plane_rows():
        r=verify_plane_row(f)
        require(r['passed'] and r['positive']>0,('continuum chart',pi,mon))
        ident=charts()[pi,mon]
        require(ident not in checked,'repeated continuum chart')
        checked[ident]=dict(sector=pi,monomial=mon,**r)
    require(set(checked)==set(charts().values()),'incomplete continuum projection family')
    return dict(rows=list(checked.values()),integer_mixed_pivots=sum(r['shape'][0]*r['shape'][1] for r in checked.values()),
                positive_pivots=sum(r['positive'] for r in checked.values()),negative_pivots=0,independent_audit=plane_charts())


def replay(log,result):
    def emit(item):
        line=json.dumps(item,separators=(',',':'),sort_keys=True)
        log.write(line+'\n');log.flush()
        print(line,flush=True)

    emit(dict(entry=Path(__file__).name,command=COMMAND,threshold=N))
    result['algebra']=algebra.audit()
    result['circuits']=circuit_data()
    for item in result['circuits']:emit(item)
    rows=dict(circuits.rows())
    require(len(rows)==9,'incomplete certificate family')
    starts={k:uniform.start_order(chart,N) for k,chart in rows.items()}
    result['affine_thresholds']={k:dict(minimum_strict_lexicographic_order=a,certified_from=b) for k,(a,b) in starts.items()}
    emit(dict(affine_thresholds=result['affine_thresholds']))
    result['uniform_certificates']={}
    # Two independent single-core replays accompany the one GMP backend.
    # On these nine rows the parent and auxiliary Python workers each use <250 MiB.
    with tempfile.TemporaryDirectory(dir=ROOT) as d, ProcessPoolExecutor(max_workers=2) as pool:
        tmp=Path(d);exe=tmp/'uniform'
        finite=pool.submit(finite_replay,rows,starts)
        continuum=pool.submit(continuum_replay)
        subprocess.run(['g++','-std=c++17','-O2',str(ROOT/'uniform.cpp'),'-l:libgmp.so.10','-o',str(exe)],
                       env={**os.environ,'TMPDIR':d},check=True)
        # Independent Python implementation of the same full affine array on
        # a representative original Schur coefficient, with the original gain.
        key=((0,1,2),(4,1,0))
        p=pilot(N)
        u=uniform.run(exe,charts()[key],N)
        require(p['negative']==0 and u['passed'] and p['shape']==u['shape'] and
                p['positive']==u['positive_coefficients'] and p['zero']==u['zero_coefficients']
                and p['degree']==u['max_degree'],'independent GMP/Python pilot mismatch')
        result['representative_original_chart']=p
        emit(dict(python_gmp_pilot=p))
        for key,chart in rows.items():
            first=starts[key][1]
            r=uniform.run(exe,chart,first,gain_step=4)
            result['uniform_certificates'][key]=r
            emit(dict(uniform=key,**r))
            require(r['passed'] and r['N']==first and r['gain_step']==4,('uniform failure',key,r))
        result['finite_prefix_certificates']=finite.result()
        for key,rr in result['finite_prefix_certificates'].items():
            emit(dict(prefix=key,first=1,last=rr[-1]['n'],positive=sum(r['positive'] for r in rr),
                      zero=sum(r['zero'] for r in rr)))
        result['independent_continuum']=continuum.result()
        emit({k:v for k,v in result['independent_continuum'].items() if k!='rows'})
    require(set(rows)==set(result['uniform_certificates'])==set(result['finite_prefix_certificates']),
            'certificate identity mismatch')
    prefix=result['finite_prefix_certificates']
    tail=result['uniform_certificates']
    result['counts']=dict(certificates=len(rows),fixed_order_rows=sum(map(len,prefix.values())),
        fixed_mixed_pivots=sum(r['positive']+r['zero'] for rr in prefix.values() for r in rr),
        fixed_positive_pivots=sum(r['positive'] for rr in prefix.values() for r in rr),
        affine_mixed_pivot_polynomials=sum(r['shape'][0]*r['shape'][1] for r in tail.values()),
        nonzero_affine_mixed_pivot_polynomials=sum(r['nonzero_pivots'] for r in tail.values()),
        positive_integer_M_coefficients=sum(r['positive_coefficients'] for r in tail.values()),
        zero_integer_M_coefficients=sum(r['zero_coefficients'] for r in tail.values()),
        negative_integer_M_coefficients=0)
    for key in rows:
        require(prefix[key][-1]['n']+1==tail[key]['N'],'fixed/affine ranges do not meet')
    common=max(r['N'] for r in tail.values())
    result['coverage']=dict(finite_prefix=[1,common-1],uniform_tail=dict(first=common,parameter='row-specific M=n-N >= 0'),
        threshold_transition='At n=64 the 122+3/2*032 pair is checked at fixed order; the other eight rows already use their affine certificate.',
        continuum='Dirichlet-multinomial limit at fixed logits',
        log_gaps='[0,infinity) x [0,infinity)',edge_domain='nonnegative orthant',
        sector_orders=list(permutations(range(3))),semidefinite_boundary='continuity in the fourth roots',
        B='arbitrary complex Hermitian 3 by 3',unresolved_orders=[],unresolved_spectra=[])
    require(len(result['coverage']['sector_orders'])==6,'incomplete sector cover')
    result.update(status='proved',full_quarter_plane_all_n_verified=True)
    emit(result['counts'])
    emit(dict(status='proved',full_quarter_plane_all_n_verified=True,coverage=result['coverage']))


def main():
    if len(sys.argv)!=1 or not __debug__:
        print('Run without arguments and with Python assertions enabled.',file=sys.stderr);return 2
    os.environ.update(OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
    if os.nice(0)<10:os.nice(10-os.nice(0))
    soft,hard=resource.getrlimit(resource.RLIMIT_AS)
    resource.setrlimit(resource.RLIMIT_AS,(min([2300*1024**2]+[v for v in (soft,hard) if v>=0]),hard))
    result=dict(status='in_progress',lean='not_run',full_quarter_plane_all_n_verified=False,
                statement='(E_{n,4}) for all integers n>=1 and C_4 in dimension three.',
                entry_command=COMMAND,dependencies='Python 3.9+, g++ C++17, 64-bit libgmp.so.10, Linux; no external certificate files.',
                derivations=dict(algebra.PROOF))
    result['derivations']['three_AM_GM_comparisons']=[
        'Write C_p for the raw coefficient of q^p in the bordered determinant after positive rescaling with g_ij=(1-(r_i/r_j)^4)r_j^(2n). Twelve C_p with a zero exponent are nonnegative by Cauchy-Binet. Three further C_p (311,221,212 in edge order 01,02,12) have direct certificates. These triples denote exponents, not vertex indices.',
        'For each of the three remaining powers b there are two certified inequalities C_b+r C_u>=0 and C_b+s C_v>=0. The verified integer powers obey u+v=2b. Thus max(0,-C_b)^2 <= rs C_u C_v. With the stated positive allocations a,c the two donor terms a C_u q^u+c C_v q^v are at least 2 sqrt(ac C_u C_v) q^b >= max(0,-C_b) q^b. Each donor is allocated at most once in total.',
        'The comparisons hold on the full nonnegative q orthant, so they apply on each of the six closed ordering sectors. This shorter certificate checks nine complete mixed-pivot arrays, without requiring coefficientwise positivity of each separately expanded ordering chart.'
    ]
    atomic_result(result)
    start=monotonic()
    with (ROOT/'verify_d3_quartic_zero_gap.log').open('w') as log:
        try:
            replay(log,result)
        except Exception as exc:
            result.update(status='incomplete',full_quarter_plane_all_n_verified=False,error=repr(exc))
            print(json.dumps({'status':'incomplete','error':repr(exc)}),file=log,flush=True)
            print(repr(exc),file=sys.stderr)
        result['elapsed_seconds']=round(monotonic()-start,3)
        result['peak_rss_kib_self']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        result['peak_rss_kib_largest_child']=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        print(json.dumps({k:result[k] for k in ('elapsed_seconds','peak_rss_kib_self','peak_rss_kib_largest_child')}),file=log)
    atomic_result(result)
    return 0 if result['full_quarter_plane_all_n_verified'] and result['status']=='proved' else 2


if __name__=='__main__':
    sys.exit(main())
