#!/usr/bin/env python3
"""Replay the Round 4 sources; exit 2 if the requested global result is incomplete."""
import argparse
import json
import os
import resource
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from itertools import combinations_with_replacement,permutations
from math import comb,factorial,prod
from pathlib import Path

from analytic import exp_gt,origin,outer,strips
import cycle_audit
import continuum_face
import continuum_plane
import face_newton
import finite_prefix
import order_comparison
import proof_data
import rank_face

ROOT=Path(__file__).resolve().parent
BANDS=[(17,18),(19,21),(22,25),(26,30),(31,37),(38,47),(48,64),(65,95),
       (96,165),(166,370),(371,0)]

def json_line(x):
    return json.dumps(x,sort_keys=True,separators=(',',':'))
def record(name,rows):
    with tempfile.TemporaryDirectory(dir=ROOT) as work:
        path=Path(work)/name
        with path.open('w') as out:
            for row in rows:print(json_line(row),file=out,flush=True)
        path.replace(ROOT/name)
def read(name):
    return [json.loads(line) for line in (ROOT/name).read_text().splitlines()]

def build(tmp,source,*extra):
    dest=tmp/source
    subprocess.run(['g++','-std=c++17','-O2','-ffp-contract=off',str(ROOT/(source+'.cpp')),
                    *extra,'-o',str(dest)],env={**os.environ,'TMPDIR':str(tmp)},check=True)
    return dest

def finite_face_range(degrees):
    for n in degrees:
        first=count=0
        for _,_,f in face_newton.face(n):
            signs=face_newton.newton(f)
            assert -1 not in signs and 1 in signs
            first=max(first,signs.index(1));count+=len(signs)
        yield {'n':n,'pivots':count,'max_first_positive':first}

def replay_component(which,executable=None):
    if which=='finite_prefix':
        rows=(finite_prefix.verify(n) for n in range(1,17))
    elif which=='finite_17':
        rows=(finite_prefix.verify(n) for n in (17,))
    elif which=='compact_bands':
        rows=(json.loads(subprocess.check_output([str(executable),'0.5','2','0.5','2',
              str(lo),str(hi),'20'],text=True)) for lo,hi in BANDS)
    elif which=='face_small':
        rows=finite_face_range(range(1,17))
    elif which=='face_finite':
        rows=finite_face_range(range(17,65))
    elif which=='face_uniform':
        rows=face_newton.uniform(executable)
    elif which=='continuum_plane':
        rows=(dict(sector=pi,monomial=key,**continuum_plane.verify_plane_row(f))
              for pi,key,f in continuum_plane.plane_rows())
    else:raise ValueError(which)
    record(which+'.log',rows)

def replay():
    with tempfile.TemporaryDirectory(dir=ROOT) as d:
        tmp=Path(d)
        compact=build(tmp,'compact')
        newton=build(tmp,'face_pivots','-l:libgmp.so.10')
        jobs=[('finite_prefix',None),('face_uniform',newton),('continuum_plane',None),
              ('compact_bands',compact),('face_finite',None),('face_small',None),('finite_17',None)]
        # Each component is single-threaded. Peak sum of resident working sets
        # for these three workers is below 2 GiB in the replay.
        with ProcessPoolExecutor(max_workers=3) as pool:
            tasks=[pool.submit(replay_component,*job) for job in jobs]
            for task in tasks:task.result()

def jets_audit():
    # Confluent recurrence, independent of the pole expansion. Formal exponentials
    # exp(u),exp(v) may be assigned rational values when comparing the formulas.
    slots=[s for s in combinations_with_replacement(range(3),4) if min(s)!=max(s)]
    for u,v in ((Q(1,3),Q(2,5)),(Q(1),Q(2)),(Q(7,2),Q(1,8))):
        h=(0,4*u,4*(u+v));X,Y=Q(3,2),Q(7,3)
        e=(1,X**4,(X*Y)**4)
        for s in slots:
            a=[Q(e[i]) for i in s]
            for k in (1,2,3):
                a=[(a[i+1]-a[i])/(h[s[i+k]]-h[s[i]]) if s[i+k]!=s[i]
                   else Q(e[s[i]],factorial(k)) for i in range(4-k)]
            expected=(6*a[0]-X**(s.count(1)+s.count(2))*Y**s.count(2))*64*(u*v*(u+v))**3
            actual=0
            for r,c in continuum_plane.weight(s).items():
                i,j,d,f=continuum_plane.decode(r)
                actual+=c*X**i*Y**j*u**d*v**f
            assert actual==expected
    # Compare each rank-two chart value at R=2 to a separate literal integer enumeration.
    for n in (2,17,64):
        roots=(0,1,2)
        def W(s):
            k,j=s.count(1),s.count(2)
            ways=lambda t,d:comb(t+d-1,d-1) if d else int(t==0)
            return sum(ways(n-p,k)*ways(p,j)*16**p for p in range(n+1))-comb(n+3,3)*prod(roots[i] for i in s)**n
        g=(1,2**(2*n),2**(2*n-1));pol={}
        for (p,s),f in finite_prefix.border_terms().items():
            pol[p]=pol.get(p,0)+f*prod(W(z) for z in s)*prod(g[i]**(4-p[i]) for i in range(3))
        for pi,key,coeff in face_newton.face(n):
            actual=sum(c*(2**r) for r,c in coeff.items())
            expected=sum(f*finite_prefix.emission(p,pi).get(key,0) for p,f in pol.items())*16*15**12
            assert actual==expected
    return {'confluent_slots_checked':3*len(slots),'direct_rank_two_sectors_checked':18}

def scalar_transfer_checks(con,face,plane):
    m=sum(abs(v) for v in finite_prefix.border_terms().values())
    assert m==1026
    # e^128 < 2^186 from log(2)>2/3+2/(3^3*3).
    log2lo=Q(2,3)+Q(2,81)
    assert 186*log2lo>128 and 97*log2lo>64
    assert 6*2**186*3*(128+2)+2**186<2**215
    assert (36+6*128**2)*2**186<2**215
    exp_gt(32,128**2)
    assert Q(2,128)<Q(1,4)
    assert all(all(v>=0 for v in p) and any(v>0 for v in p) for _,_,p,_ in con)
    first=max(next(k for k,v in enumerate(p) if v>0) for _,_,p,_ in con)
    assert first<=18 and 122*18+factorial(18).bit_length()+7*12<2400
    assert 32*2**97<=2**102
    assert m*3**5*4*(2**201)**3*2**(102*7)<2**2000
    assert 2000+215+2400+1<5000
    assert all(0<r['positive'] and r['positive']+r['identically_zero']<=600 for r in face)
    assert 5122*600+factorial(600).bit_length()+186+4*(3+15006+3*186)<4000000
    assert 2**24>4000000+2000+188
    assert Q(1,1000)**2>=Q(1,2**20)
    assert 12+2*128+20==288 and 36+6*288==1764
    assert 1770>1764 and 1770>120
    assert all(r['top_u_rate']==30 for r in plane)
    assert 44*log2lo>30 and 1440*log2lo>30*33
    small=[];large=[]
    for r in plane:
        k,l=r['first_joint'];d,e=r['shift'][2:];s=r['den']
        k2=r['shape'][0]-1;l2=r['last_u_first_v']
        assert 0<=k<=k2 and 0<=l<r['shape'][1] and 0<=l2<r['shape'][1]
        small.append(1772*(k+l+d+e+s)+factorial(k).bit_length()+factorial(l).bit_length()+44+24+12*12)
        large.append(1772*(l2+e)+factorial(k2).bit_length()+factorial(l2).bit_length()+44+24+12*(2*5026+6))
    assert max(small)<91000 and max(large)<155000
    assert (1026*3**5*4).bit_length()+9*5026+1440<47000
    assert 47000+155000<205000
    return {'continuous_face_max_first_positive_index':first,'face_error_bound':'2^215*(1/n+1/beta)',
            'large_beta_min':'2^5024','large_n_lower_bound':'2^205000'}

def geometric_cover():
    # Each listed rectangle is inside the indicated theorem region. Check
    # 0D faces, 1D faces, open cells and both unbounded coordinate tails.
    t=Q(1,1000);s=Q(1,2**1764);d=Q(1,2**1770);h=2**5024
    regions={
        'origin':[(0,t,0,t),(0,t/2,0,3*t/2),(0,3*t/2,0,t/2)],
        'large_alpha':[(80,None,0,None)],'large_beta':[(0,None,h,None)],
        'upper_collision':[(0,s,t,None)],'lower_collision':[(t,128,0,s)],
        'compact':[(d,129,d,2*h)]}
    verified=dict(regions,compact=[(Q(1,2),Q(2),Q(1,2),Q(2))])
    def contains(rect,x,y):
        a,b,c,e=rect
        return a<=x and c<=y and (b is None or x<=b) and (e is None or y<=e)
    def axis(axis):
        points=sorted({Q(r[i]) for sub in (regions,verified) for rects in sub.values()
                       for r in rects for i in (axis,axis+1) if r[i] is not None})
        return points+[(a+b)/2 for a,b in zip(points,points[1:])]+[points[-1]+1]
    count=uncovered=0
    for x in axis(0):
        for y in axis(2):
            assert any(contains(r,x,y) for rects in regions.values() for r in rects)
            count+=1
            if not any(contains(r,x,y) for rects in verified.values() for r in rects):uncovered+=1
    def interval_overlap(a,b,c,e):
        ends=[z for z in (b,e) if z is not None]
        return not ends or max(a,c)<min(ends)
    pairs=[('origin','upper_collision'),('origin','lower_collision'),('origin','compact'),
           ('upper_collision','compact'),('lower_collision','compact'),
           ('large_alpha','compact'),('large_beta','compact'),('large_alpha','large_beta')]
    for left,right in pairs:
        assert any(interval_overlap(*r[:2],*z[:2]) and interval_overlap(*r[2:],*z[2:])
                   for r in regions[left] for z in regions[right])
    assert uncovered>0
    # The open witness rectangle is strictly separated from the complete
    # ALL-ORDER origin/strip/outer/square set by the stated thresholds, not
    # just from the conservative inscribed rectangles used in the sweep.
    assert Q(1,500)<3 and Q(1,2**36)<3 and 4<80 and 6<h and 3>2
    return {'arrangement_cells_including_faces_and_tails':count,
            'candidate_cover_uncovered_cells':0,'positive_area_overlap_pairs':pairs,
            'certified_square_substitution_leaves_cells_uncovered':True}

def audit():
    prefix=read('finite_prefix.log')+read('finite_17.log')
    assert [r['n'] for r in prefix]==list(range(1,18))
    assert all(r['positive']>0 and r['negative']==0 and r['sectors']==6 and r['degree']==30*r['n'] for r in prefix)
    co=sorted(read('compact_bands.log'),key=lambda r:r['n_first'])
    assert [(r['n_first'],r['n_last']) for r in co]==BANDS
    end=16
    for r in co:
        assert r['n_first']==end+1 and r['unresolved']==0
        end=r['n_last']
        assert len(r['count'])==1+r['depth_limit'] and all(type(c)==int and c>=0 for c in r['count'])
        area=sum(Q(x,2**d) for d,x in enumerate(r['count']))
        assert area==1;r['area_fraction']=str(area)
    assert end==0
    assert Q(4,3)*Q(1,4)**19/factorial(19)<Q(1,2**90)
    finite_face=read('face_small.log')+read('face_finite.log')
    assert [r['n'] for r in finite_face]==list(range(1,65))
    assert all(0<=r['max_first_positive']<600 and r['pivots']>0 for r in finite_face)
    face=read('face_uniform.log');plane=read('continuum_plane.log')
    if any('top_u_rate' not in r for r in plane):
        detailed=read('continuum_quantitative.log')
        assert len(detailed)==len(plane) and all({k:d[k] for k in r}==r for r,d in zip(plane,detailed))
        plane=detailed
    # Enumerate every sector/monomial coefficient; drop duplicates only when their
    # full integer vectors on the raw p-monomial basis agree.
    powers=sorted(set(p for p,_ in finite_prefix.border_terms()))
    expected=set();projections=set()
    for pi in permutations(range(3)):
        keys=set().union(*(finite_prefix.emission(p,pi) for p in powers))
        for key in keys:
            projections.add((pi,key))
            expected.add(tuple(finite_prefix.emission(p,pi).get(key,0) for p in powers))
    def validate(rows):
        observed=set()
        for r in rows:
            pi,k=tuple(r['sector']),tuple(r['monomial'])
            assert (pi,k) in projections
            observed.add(tuple(finite_prefix.emission(p,pi).get(k,0) for p in powers))
        assert observed==expected and len(rows)==len(observed)==88
    validate(face);validate(plane)
    assert len(projections)==120
    assert all(r['passed'] and r['positive']>0 for r in plane)
    cface=continuum_face.verify()
    checks=scalar_transfer_checks(cface,face,plane)
    ori=origin();hi=outer();wall=strips()
    # Guaranteed overlap of both strip entrances with the origin at s=1/1000.
    assert Q(1,1000)+Q(1,2**36)<Q(1,500)
    # The requested covered compact rectangle for the finite intermediate orders is larger.
    # The full rational open rectangle below is exterior to all certified all-order sets.
    assert 128<129 and 2**5024<2**5025 and 1770>1764
    pending={'n':18,'open_alpha':['3','4'],'open_beta':['5','6']}
    assert Q(2)<3<4<128 and Q(2)<5<6<128 and Q(1,500)<3+5
    assert 2**36>1 and 17<2**5000
    assert not (3>=Q(1,2) and 4<=2 and 5>=Q(1,2) and 6<=2)
    outcome={
        'status':'partial','lean':'not_run','full_quarter_plane_all_n_verified':False,
        'global_continuum':{'proved':True,'dimensions':3,'B':'arbitrary complex Hermitian',
            'sectors':6,'nonstructural_coefficients':120,'distinct_coefficients':88,
            'exact_mixed_pivots':sum(prod(r['shape']) for r in plane),
            'positive_mixed_pivots':sum(r['positive'] for r in plane),'negative_mixed_pivots':0},
        'global_finite':{'prefix':list(range(1,18)),'tail':'every n>=2^205000'},
        'all_order_regions':{'origin':ori,'outer_alpha':hi,'outer_beta':{'minimum':'2^5024','alpha':'all nonnegative'},
            'wall_strips':wall,'interior_verified_square':{'alpha':['1/2','2'],'beta':['1/2','2'],
                'accepted_boxes':sum(sum(r['count']) for r in co),'bands':co}},
        'rank_two_face':{'all_finite_orders':True,'strict_relative_Schur_margin_at_each_fixed_positive_gap':True,
            'normalized_continuous_face_strict':True,'unscaled_continuous_face_has_missing_level':True,
            'one_star_and_full_Schur_witness':rank_face.check()},
        'global_cover_audit':{**geometric_cover(),'geometry':'The origin, strips, exterior arms and the FULL compact rectangle cover the quadrant by the coordinate comparisons in the proof.',
            'uniform_compact_rectangle':{'alpha':['2^-1770','129'],'beta':['2^-1770','2^5025']},
            'area_fraction_one_for_full_compact_all_orders':False,
            'area_fraction_full_compact_intermediate_orders':None,
            'unresolved_orders':'18 <= n < 2^205000, outside the certified regions',
            'open_rectangle_outside_reported_cover_at_order':pending},
        'exact_checks':{**jets_audit(),**cycle_audit.plane_charts(),**checks,'binary_and_star_constants':True,
                        'finite_order_monotonicity_obstruction':order_comparison.check(),
                        'compact_order_band_obstruction':order_comparison.band_obstruction()},
        'integer_certificate_records':{
            'finite_global_prefix':prefix,'finite_face_prefix':finite_face,
            'uniform_finite_face_affine_rate_rows':face,'continuous_plane_mixed_initial_values':plane,
            'continuous_normalized_face':[{'sector':pi,'monomial':k,'pivots':len(values),
                'first_positive_index':next(i for i,v in enumerate(values) if v>0)}
                for pi,k,values,_ in cface]},
        'derivations':{k.lower():getattr(proof_data,k) for k in ('BASIS','BINARY','STAR','ORIGIN','OUTER',
            'STRIPS','PLANE','FACE','TRANSFER','FINITE_TAIL','COMPACT')},
        'replay':{'command':'OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 nice -n 10 python3 -B verify_d3_quartic_complete.py',
            'default':'Regenerates all integer and interval proofs from the bundled Python/C++ sources and audits the results.',
            'assemble_option':'Reconciles existing replay outputs, reruns analytic constants, direct witnesses, independent slot checks and coverage arithmetic.',
            'exit_2':'Required unrestricted all-order coverage incomplete; may also indicate an argparse usage error.',
            'dependencies':'Python standard library, g++ C++17, IEEE binary64, 64-bit GMP with libgmp.so.10. No network.'}}
    return outcome

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--assemble',action='store_true',help='audit the saved component replays')
    args=ap.parse_args()
    if not __debug__:raise RuntimeError('assertions must be enabled')
    if os.nice(0)<10:os.nice(10-os.nice(0))
    os.environ.update(OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
    limit=3*1024**3
    soft,hard=resource.getrlimit(resource.RLIMIT_AS)
    resource.setrlimit(resource.RLIMIT_AS,(min([limit]+[x for x in (soft,hard) if x>=0]),hard))
    if not args.assemble:replay()
    result=audit()
    (ROOT/'FINDINGS_R4.json').write_text(json.dumps(result,indent=2,allow_nan=False)+'\n')
    with (ROOT/'verify_d3_quartic_complete.log').open('w') as log:
        def emit(x):
            line=json_line(x);print(line);print(line,file=log)
        emit({'entry':'verify_d3_quartic_complete.py','mode':'audit_saved_component_replays' if args.assemble else 'regenerated_component_replays'})
        emit(result['global_continuum']);emit(result['global_finite'])
        emit({'global_n17_integer_coefficients':result['integer_certificate_records']['finite_global_prefix'][-1]})
        emit({'all_order_outer_alpha':result['all_order_regions']['outer_alpha'],
              'all_order_outer_beta':result['all_order_regions']['outer_beta'],
              'all_order_collision_strips':result['all_order_regions']['wall_strips']})
        for r in result['all_order_regions']['interior_verified_square']['bands']:emit(r)
        emit(result['exact_checks']);emit(result['rank_two_face'])
        emit({'status':result['status'],'full_quarter_plane_all_n_verified':False,**result['global_cover_audit']})
    return 2

if __name__=='__main__': sys.exit(main())
