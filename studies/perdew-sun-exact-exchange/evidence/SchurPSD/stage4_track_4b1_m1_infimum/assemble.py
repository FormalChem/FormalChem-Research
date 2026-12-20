"""Combine checked entries and measurements. No LP values enter the bracket."""
from fractions import Fraction as F
import json
from pathlib import Path
import platform
import numpy
import scipy
from primal import pi_range, decimal, require
from certify_extended import PI_HI

WORK = Path('.work')


def pairs(items):
    result = dict(items)
    require(len(result)==len(items), 'duplicate key')
    return result


def strict(path):
    return json.loads(Path(path).read_text(),object_pairs_hook=pairs,
                      parse_constant=lambda c: (_ for _ in ()).throw(ValueError(c)))


def cost(z):
    alpha = F(z['alpha'])
    c0 = sum(F(x[0])**2 for b in z['blocks'] for x in b['factors']+b.get('imag',[]))
    require(c0==F(z['c0']), 'contact')
    k,h = [[F(x) for x in z[key]] for key in ('knots','h')]
    moment = sum((b-a)*(x*(2*a+b)+y*(a+2*b))/6 for a,b,x,y in zip(k,k[1:],h,h[1:]))
    return alpha+c0+4*PI_HI*moment


def measure(label):
    seconds,rss = (WORK/(label+'.time')).read_text().split()
    return dict(elapsed_s=float(seconds),peak_rss_KiB=int(rss))


def track(name, refine=False):
    path = 'extended_refined.json' if refine else name+'.json'
    z = strict(path)
    p = strict(WORK/(name+'_pricing.json'))
    h = strict(WORK/(name+'_holdout.json'))
    if refine:
        h = strict(WORK/'refined_holdout.json')
    log = (WORK/('refined_verify.log' if refine else name+'_verify.log')).read_text()
    require('PASS covering (0,1] x [0,infinity)' in log, 'continuum')
    exact = cost(z)
    require('exact upper objective '+str(exact)+'\n' in log, 'objective mismatch')
    ceil = decimal(exact,12,True)
    require('continuum certified C <= '+ceil in log, 'ceiling')
    if name=='compatible':
        require('3D full regularized Schur Gram PASS' in log, 'canonical cloud')
    else:
        require('unit self-tests PASS' in log and 'rational cost PASS' in log,'complex checker')
    hist = p.pop('history')
    p.update(hist[-1], first_round=hist[0], converged_in_unrestricted_cone=False)
    proof = dict(input=path, exact_upper=str(exact), ceiling=ceil, exact_c0=z['c0'],
                 widths=len(z['p']), rates=len(z['y']), knots=len(z['h']),
                 blocks=[dict(kind=b['kind'],mod=b['mod'],rank=len(b['factors'])) for b in z['blocks']],
                 imaginary_rows=sum(any(F(v) for v in row) for b in z['blocks'] for row in b.get('imag',[])),
                 coverage=next(l for l in log.splitlines() if l.startswith('PASS covering')),
                 tail=next(l for l in log.splitlines() if l.startswith('direct Delta tail')))
    return dict(finite_pricing=p,holdout=h,continuum=proof)


def assemble():
    primal = strict(WORK/'primal.json')
    proof = primal['best_nontrivial']
    # Keep only the winning exact fractions in the summary, retaining every
    # outward decimal pair and width for the vector-family search.
    primal['rows'] = [{k:v for k,v in r.items() if k in ('outer_group_cells','E_lower','E_upper')}
                      for r in primal['rows']]
    primal.update(marginal_all_r=True, A_le_one=True, K_factorization='c T* T + 2w exp(-k)',
                  contact='B=K1, BB* <= M(0) K <= K', full_spectrum=True,
                  energy='Newton shell sum, heat loss <= 4 pi t ||rho||_2^2, Poisson 2w/pi',
                  proof_source='primal.py', rank_one_control=primal['rows'][0],
                  source_of_lower_gain='cubic interpolation and finer radial subdivision',
                  C5_scope='coefficient matrix only', sampled_single_frequency_assumption=False)
    lower = F(proof['E_lower_exact'])
    tm = {name:track(name) for name in ('compatible','extended')}
    initial = tm['extended']
    tm['extended'] = track('extended',refine=True)
    tm['extended']['initial_lift'] = dict(holdout=initial['holdout'],continuum=initial['continuum'])
    uppers = {k:F(v['continuum']['exact_upper']) for k,v in tm.items()}
    winner = min(uppers,key=uppers.get)
    upper = uppers[winner]
    goal = F('0.0003')
    pi0,pi1 = pi_range()
    factor = (F(1174,1000)*F(3,4))**3*6
    tlo,thi = F('1.09243721447384342935235999601613735'), F('1.09243721447384342935235999601613736')
    require(tlo**3 < factor/pi1 and factor/pi0 < thi**3, 'PS enclosure')
    verdict = ('BREAKTHROUGH' if upper**3 < factor/pi1 else
               'OBSTRUCTION' if lower**3 > factor/pi0 else 'UNDECIDED')
    baseline = strict('../stage4_probe_m1_infimum/PROBE_4B0_RESULT.json')
    drop = F(baseline['continuum_upper_exact_rational'])-upper
    gain = lower-F(baseline['primal_best_feasible_lower_decimal'])
    require(upper>=lower,'ordering')
    for name, u in uppers.items():
        tm[name]['bracket_width_upper'] = decimal(u-lower,24,True)
    labels = ['ref_build','ext_build','prototype','primal']
    for name in tm:
        labels.extend([name,name+'_repair',name+'_verify'])
    labels.extend(['refine','refined_verify'])
    metrics = {label:measure(label) for label in labels}
    pilot = (WORK/'prototype.log').read_text()
    require(pilot.count('extended continuum certified')==2,'both prototypes')
    pilot_lines = [l for l in pilot.splitlines() if l.startswith(
        ('prototype mixed','mixed alpha','pure E tail','direct Delta','extended continuum certified'))]
    return dict(verdict=verdict, status='partial' if verdict=='UNDECIDED' else 'complete',
                target_expression='1174/1000 * 3/4 * (6/pi)^(1/3)',
                target_interval=[decimal(tlo,35),decimal(thi,35,True)],
                lower_exact=str(lower),upper_exact=str(upper),lower=decimal(lower,27),
                upper=decimal(upper,27,True),continuum_upper_rounded=decimal(upper,12,True),
                best_upper_track=winner,bracket_width_exact=str(upper-lower),
                bracket_width_upper=decimal(upper-lower,24,True),goal_width=float(goal),
                width_goal_met=upper-lower<=goal,side_of_target_known=verdict!='UNDECIDED',
                upper_improvement_floor=decimal(drop,24),
                lower_gain_vs_reported_decimal=decimal(gain,27),
                compatible_minus_extended=decimal(uppers['compatible']-uppers['extended'],24),
                primal=primal,dual=tm,prototype=pilot_lines,
                scope=dict(mixed_EY='prototype only, Fourier norm charged to alpha',
                           pure_E='prototype only, slowest negative contact',
                           m4='prototype only',extended_search='directed complex E m<=2 + real Y',
                           pricing='fixed whitened E, contact + truncated normalized radial Gram; archive scales free',
                           stopping_limits=dict(min_pricing_eig_gt=-1.e-5,rounds=150,
                                                wall_s=1200,peak_rss_GiB=7),
                           interpretation='each finite dictionary separately; no infinite optimum inferred'),
                rejected=[dict(stage='initial compatible export',status='failed',
                               reason='zero archived Y weight, canonical cloud missing Y',
                               action='active independent Yukawa factor, full re-export and replay'),
                          dict(stage='first active Yukawa export',status='failed',
                               reason='positive residual at node t=0.0930725 u=0.55115 lower=1.08774e-07',
                               holdout=[641,1097],positive_holdout_deficit=0,
                               action='denser theta grids for repair and independent holdout'),
                          dict(stage='1B refined input',status='failed',
                               reason='32-bit knot grid rejected 35-bit dyadics',
                               action='35-bit integer weights, knot extent <=128, full prototype and coverage replay')],
                resources=dict(cpu_only=True,cpus='0-2',CRNT_BUILD_SLOTS=8,
                               OMP_NUM_THREADS=2,OPENBLAS_NUM_THREADS=2,MKL_NUM_THREADS=2,
                               python=platform.python_version(),numpy=numpy.__version__,scipy=scipy.__version__,
                               measurements=metrics,largest_process_peak_KiB=max(v['peak_rss_KiB'] for v in metrics.values()),
                               sum_run_maxima_KiB=sum(v['peak_rss_KiB'] for v in metrics.values()),
                               method='GNU time %e %M per command; overlapping stages; replay serial by default'),
                not_run=['Lean','GPU','Slurm','unrestricted optimum proof'])


if __name__=='__main__':
    obj = assemble()
    text = json.dumps(obj,indent=2,allow_nan=False)+'\n'
    Path('summary.json').write_text(text)
    strict('summary.json')
    print(obj['verdict'],obj['lower'],obj['upper'],obj['bracket_width_upper'])
