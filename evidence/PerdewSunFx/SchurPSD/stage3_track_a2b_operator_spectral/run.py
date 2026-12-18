"""WP-A2b. Replay via bash run.sh >run_log.txt 2>&1."""
import json
import os
import resource
import time
import numpy as np
import scipy
from spectral import ROOT, PS, ps_interval, run_axis
from cartesian import run_cube, DIAGONAL
from extremal import record
from search import equal_pairs, sample_profiles
from radial import mass_series


def encode(x):
    if isinstance(x,np.ndarray):
        return x.tolist()
    if isinstance(x,np.generic):
        return x.item()
    raise TypeError(type(x))


def main():
    t0 = time.monotonic()
    def log(*args):
        print(f'{time.monotonic()-t0:7.2f}s',*args,flush=True)
    env = dict(affinity=sorted(os.sched_getaffinity(0)),numpy=np.__version__,
               scipy=scipy.__version__,AS_bytes=resource.getrlimit(resource.RLIMIT_AS)[0],
               omp=os.environ['OMP_NUM_THREADS'],openblas=os.environ['OPENBLAS_NUM_THREADS'])
    log('WP-A2b. Replay from this directory with bash run.sh >run_log.txt 2>&1')
    log(env)
    prior = json.loads((ROOT.parent/'stage3_track_a2_nonlocal_palsson/summary.json').read_text())
    d0 = prior['search']['overlap']['selected'][0]
    data = dict(classification='OBSTRUCTION',scope='Exact zero-pair-residual scalar operator completion with form-PSD screens only',
                general_Schur_and_Perdew_Sun='UNDECIDED',PS_formula=prior['PS_formula'],
                PS_interval=ps_interval(),PS_float=PS,environment=env,
                numerical_scope='Floating Nyström, projected Ritz and optimization estimates. No continuum spectral enclosures. '
                                'Residuals measure eigen-equation errors, not truncation or missing eigenvalues.',
                screens='c0 Id + a F_scr a PSD as a quadratic form. Same or higher total scalar charge at any fixed price '
                        'and fixed pair remainder, including partial M2 plus Hermite and Yukawa. See spectral.py. '
                        'Positivity against one exchange hole alone would not suffice.',
                analytic=record(),cartesian_diagonal=DIAGONAL,
                definitions=dict(grid='[radial midpoints, polar Gauss nodes per half for equal pairs or full otherwise, ell_max]',
                    spectrum='Axis entries without suffix are even in z for equal pairs. m0_projected removes g there. '
                             'Cube keys count odd coordinates, multiplicities 1,3,3,1. The invariant block is all-even.',
                    lower='Feasible dual test for the grid, using projected Rayleigh vector. See spectral.py.',
                    upper='Top of repriced operator plus row cost, F_scr=0. Nonnegative prices.',
                    hybrid='Separate conditional bound in hybrid.py. Project out each cell mean, allow a spatially variable '
                           'diagonal and pay the pair remainder. Valid only if the normalized projected spectral maximum '
                           '(largest algebraic eigenvalue) is at most 1. No interval verification.',
                    analytic='extremal.py, sharp fixed-mass sup inf, form-PSD and zero residual.'),
                holdouts={})
    log('PS',data['PS_interval'],'prior selected d',d0)
    log('Sharp zero-residual supremum',data['analytic']['formula'],
        'N=1 cubed ratio to PS',data['analytic']['sharp_N1_cube_over_PS_cube'])
    for q in data['analytic']['sequence']:
        log('core+halos',q['centers'],'R',q['R'],'projected trial',q['projected_trial'],'sup',q['sharp_sup'])
    names = [('droplets_2_d1.1',1.1),('adversarial_overlap',d0),('droplets_8_d1.45',1.45)]
    for key,d in names:
        levels = []
        cube = key.startswith('droplets_8')
        grids = (32,48,64) if cube else [(80,60,48),(144,96,88),(240,144,128)]
        for grid in grids:
            row = run_cube(grid,d) if cube else run_axis(d,grid,hybrid=True)
            levels.append(row)
            hy = row['hybrid']
            log(key,grid,'zero-residual [%.11f,%.11f] delta %+.9f gap %.2g'%(
                row['lower'],row['upper'],row['minus_PS'],row['gap']),
                'hybrid %.11f delta %+.9f max %.7f'%(hy['conditional_cost'],hy['minus_PS'],1-hy['condition_margin']))
            log('spectrum',json.dumps(row['spectrum'],default=encode),
                'max residual %.2g'%row['max_spectral_residual'])
        last,prev = levels[-1],levels[-2]
        data['holdouts'][key] = dict(d=d,prior_screen=prior['results'][key]['screen_score'],levels=levels,
            last_change=last['upper']-prev['upper'],hybrid_last_change=(
                last['hybrid']['conditional_cost']-prev['hybrid']['conditional_cost']),
            hybrid_margin_last_change=last['hybrid']['condition_margin']-prev['hybrid']['condition_margin'])
    data['equal_pairs'] = scan = equal_pairs()
    for r in scan['levels']:
        log('equal-pair peak',r['grid'],'d',r['d'],'lower',r['lower'],'upper',r['upper'],
            'hybrid',r['hybrid']['conditional_cost'],'margin',r['hybrid']['condition_margin'])
    log('previous floor at peak failed with margin',scan['failed_fixed_floor']['condition_margin'])
    for k in (2,3):
        data[f'profiles_{k}'] = search = sample_profiles(k)
        best = search['best_by_fine_lower']
        log('warped centers',k,'sample size',2**search['power'],'best',best['lower'],best['upper'],
            'parameters',best['par'] if k==3 else [best['d'],*best['profile']])
        for rows in search['levels']:
            log('finalist',[(float(r['upper']),float(r['gap']),r['status']) for r in rows])
    data['radial_series'] = series = mass_series()
    for r in series:
        log('Lane n',r['n'],'N',r['N'],'bare',r['bare']['ell_top'],'mixed',r['mixed']['ell_top'],
            'mixed c0',r['mixed']['c0'],'bare optimized',r['bare']['optimum']['upper'])
    data['peak_rss_kib'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    data['elapsed_s'] = time.monotonic()-t0
    data['numerical_screen'] = dict(
        zero_residual_below=[k for k,r in data['holdouts'].items() if r['levels'][-1]['upper']<PS],
        hybrid_below=[k for k,r in data['holdouts'].items() if all(
            v['hybrid']['condition_margin']>0 and v['hybrid']['minus_PS']<0 for v in r['levels'])],
        continuum_hybrid_certification='not_run',all_density_hybrid_bound='unknown')
    (ROOT/'summary.json').write_text(json.dumps(data,default=encode,indent=2,allow_nan=False)+'\n')
    log('OBSTRUCTION for scalar zero residual. Full Schur and Perdew-Sun UNDECIDED.',data['numerical_screen'])
    log('Peak RSS',data['peak_rss_kib'],'KiB')


if __name__=='__main__':
    main()
