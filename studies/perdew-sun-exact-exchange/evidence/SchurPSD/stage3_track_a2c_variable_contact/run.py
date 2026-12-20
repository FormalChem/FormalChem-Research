"""Run with bash run.sh >run_log.txt 2>&1 inside this directory."""
import json
import os
from pathlib import Path
import resource
import sys
import time
import numpy as np
import scipy

ROOT = Path(__file__).resolve().parent
A2B = ROOT.parent/'stage3_track_a2b_operator_spectral'
sys.path.insert(1,str(A2B))
from spectral import PS, C1, run_axis, ps_interval
from cartesian import run_cube
from space import Grid,cluster,droplets
import radial
import certificates
import barrier

START = time.monotonic()


def log(*args):
    print('%6.1fs'%(time.monotonic()-START),*args,flush=True)


def encode(x):
    if isinstance(x,np.generic):
        return x.item()
    raise TypeError(type(x))


def report(rows,key,result):
    rows.append(dict(case=key,**result))
    r = result['fixed']
    line = '%s N=%d %s contrast=%.5f raise=%.6g minL=%.6g lambda=%.6f J/I=%.9f sampled_pass=%s'%(
        key,result['N'],result['screen'],result['contrast'],result['max_M_raise'],result['min_L'],
        r['lambda_max'],r['conditional_J_over_I'],r['sampled_pass'])
    for kind in ('budget','local','additive'):
        if result.get(kind):
            line += ' %s_lambda=%.6f'%(kind,result[kind]['lambda_max'])
    log(line)


def replay():
    old = json.loads((A2B/'summary.json').read_text())
    rows = {}
    for key,case in old['holdouts'].items():
        cube = key.startswith('droplets_8')
        d = case['d']
        grid = 32 if cube else (80,60,48)
        row = (run_cube(grid,d) if cube else run_axis(d,grid,False,hybrid=True))['hybrid']
        before = case['levels'][0]['hybrid']
        fine = case['levels'][-1]['hybrid']
        rows[key] = dict(d=d,grid=grid,replay=row,
            change_from_same_grid=row['conditional_cost']-before['conditional_cost'],
            lambda_change=before['condition_margin']-row['condition_margin'],
            archived_finest=fine,archived_finest_C1_plus_fees=C1+fine['price_clip']+2*fine['extra_contact'])
        log('replay',key,'cost',row['conditional_cost'],'lambda',1-row['condition_margin'],
            'same grid change',rows[key]['change_from_same_grid'])
    return rows


def main():
    data = dict(classification='UNDECIDED',
        restricted_method='OBSTRUCTION',
        scope='Stage 3 Gate A2-2: full Schur and Perdew-Sun undecided. No primal hole or finite-rank RDM counterexample.',
        PS=PS,PS_interval=ps_interval(),C1_reference=C1,
        environment=dict(affinity=sorted(os.sched_getaffinity(0)),numpy=np.__version__,
            scipy=scipy.__version__,AS_bytes=resource.getrlimit(resource.RLIMIT_AS)[0],
            omp=os.environ['OMP_NUM_THREADS'],openblas=os.environ['OPENBLAS_NUM_THREADS']),
        numerical_scope='Floating midpoint or Gauss quadrature and Ritz estimates only. Eigen-equation residuals exclude discretization error and do not bound missed modes. Conditional costs with failed spectra are invalid.',
        definitions=dict(holdouts='Recomputed coarsest WP-A2b grid plus separately marked archived finest. Reflection symmetry equalizes M means. Small floor costs and no clipping on archived cases.',
            cells='d=max(eps,L), eps=.016 for drops, .032 for crystal, .016*(I/N)/1.374 for shells. For M2 the self term uses K+2F. For Yukawa charge the graph diagonal too.',
            fixed='Product T from hybrid.py. Pair_positive integrates actual positive part on grid. Envelope substitutes integral delta.',
            budget='Same product T. Largest uniform floor exhausting the PS envelope. Null if even zero floor is too expensive. Local replaces floor by c rho^(1/3) with c fitted per instance.',
            additive='Smaller product coefficient plus additive terms preserving both marginals and positivity, same fixed floor and cost. See cells.py.',
            omit_T_lambda_only='Diagnostic with T deleted, not a valid row completion.',
            crystal='Free-space q^3 cluster of edge 1.45 tiles from a periodic Lane density, radius 1. No periodic images in Coulomb convolution.',
            asymmetric='Lane balls of radii in case label, adjacent spacings in order. Overlaps split on one grid plane, renormalized on each side.',
            screens='M2 uses WP-A2 original 13 atoms at I/N radially or 0.15 I/N in 3D. Yukawa rate I/N plus PSD contact. No fit of screen weights in the grid experiments.',
            angular='Shell spectra list projected ell=0, then ell=1 (dominates higher bare sectors), through ell=4 for M2. Cartesian grid uses all nodal directions.',
            rigorous='barrier.py and radial.py give restricted analytic obstructions. certificates.py gives exact subclass improvements. Lean and continuum grid error certification not_run.'),
        asymmetric=[],shells=[],crystal=[])
    log('WP-A2c replay with bash run.sh >run_log.txt 2>&1',data['environment'])
    log('PS',data['PS_interval'])
    data['two_cell_obstruction'] = barrier.record()
    log('All two-cell partitions, variable diagonal and form-PSD screens: J/I lower',
        data['two_cell_obstruction']['Y_over_I_lower_approx'])
    data['onion_obstruction'] = radial.dipole_record()
    log('Shell dipole lower',data['onion_obstruction']['ratio_lower_approx'])
    data['lane'] = certificates.lane()
    data['M2'] = certificates.m2()
    log('Lane N through',data['lane']['N_float'],'M2 threshold',data['M2']['new_atoms']['T_float'],
        'Bernstein cells',data['M2']['certificate']['fraction_verification']['cell_count'])
    data['holdouts'] = replay()
    for name,N in ([('lane',n) for n in (2,4,8,16,64)]+
                   [('core_halo',8),('exponential',12),('cusp',12)]):
        for order in (8,16):
            for screen in ('bare','M2'):
                report(data['shells'],name+'_'+str(order),radial.solve(name,N,order,screen))
    for n in (12,16):
        for q in (2,3,4):
            grid = Grid(*cluster(q,n,1.45))
            for s in (('bare','M2','Yukawa') if n==12 else ('bare',)):
                report(data['crystal'],'tile_'+str(n),grid.solve(s,.032,
                    tune=(s=='bare' and n==16),compare=(s=='bare')))
            del grid
    cases = [([.5,2.],[d]) for d in (1.25,1.8,2.5,4.)]+[
             ([1.,.5,2.],[1.5,2.5]),([.5,1.,2.],[1.5,5.])]
    for h in (.08,.06):
        for radii,spacing in cases:
            key = 'radii=%s d=%s h=%s'%(radii,spacing,h)
            grid = Grid(*droplets(np.array(spacing),radii,h))
            for s in (('bare','M2','Yukawa') if h==.08 else ('bare',)):
                report(data['asymmetric'],key,grid.solve(s,.016,tune=(s=='bare' and h==.08)))
            del grid
    rows = data['asymmetric']+data['crystal']+data['shells']
    data['numeric_summary'] = dict(count=len(rows),min_contrast=min(r['contrast'] for r in rows),
        fixed_sampled_pass=sum(bool(r['fixed']['sampled_pass']) for r in rows),
        largest_fixed_residual=max(r['fixed']['max_residual'] for r in rows))
    data['elapsed_s'] = time.monotonic()-START
    data['peak_rss_kib'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    (ROOT/'summary.json').write_text(json.dumps(data,indent=2,default=encode,allow_nan=False)+'\n')
    log('Grid diagnostics',data['numeric_summary'],'RSS KiB',data['peak_rss_kib'])
    log('OBSTRUCTION for prescribed cell method. Full Schur, Perdew-Sun UNDECIDED.')


if __name__=='__main__':
    main()
