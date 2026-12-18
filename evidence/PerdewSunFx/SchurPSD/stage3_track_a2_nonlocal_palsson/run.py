"""WP-A2 numerical gate. Run through run.sh with the existing SciPy environment."""
import argparse
import json
from math import pi
import os
import resource
import time

import numpy as np
import scipy

from densities import ZERO, Problem, droplets, radial
from engine import engine
from kernels import ALPHA, C0, HERE, M2, Mellin, number
from search import make_case, search
from variation import C1, PREVIOUS, PS, Variation, threshold


def dump(path, data):
    def cast(x):
        if isinstance(x, np.generic):
            return x.item()
        raise TypeError(str(type(x)))
    path.write_text(json.dumps(data, default=cast, indent=2, allow_nan=False)+'\n')


def cases(runs):
    for name, masses in [
            ('uniform', [1, 2, 8, 64, 216, 1000]), ('lane', [1, 1.03, 2, 5, 10, 64]),
            ('core_halo', [2, 5]), ('steep', [2, 8]), ('double_shell', [3, 10]),
            ('exponential', [1, 3, 12]), ('gaussian', [1, 2, 8]), ('cusp', [1, 4, 12]),
            ('layers', [14])]:
        for N in masses:
            yield f'{name}_{N}', lambda n: Problem([radial(n, name, N)])
    for count in [2, 3, 4, 8]:
        for d in [4., 2., {2:1.1, 3:1.75, 4:1.75, 8:1.45}[count]]:
            yield f'droplets_{count}_d{d}', lambda n: droplets(n, count, d)
    archive = json.loads((HERE.parent/'m1_beyond/beyond_schur_attack/nested.json').read_text())
    yield 'archive_radial', lambda n: make_case('log_spline', archive['radial']['parameters'], n)
    for name, res in runs.items():
        yield 'adversarial_'+name, lambda n: make_case(name, res['selected'], n)


def solve_case(name, b, mellin, variation, panels, modes, coarse):
    result = b.solve(mellin, panels, detail=not coarse, modes=modes)
    candidates = {result['branch']: result['best']}
    if len(b.shells) == 1 and b.copies[0] == 1:
        v = variation.radial(b.shells[0])
        result['M2_variation'] = v
        candidates['M2_variable_scale'] = v['with_variation']
    if name.startswith('uniform'):
        mass = int(round(b.N))
        candidates['M2_ball_overlap'] = variation.uniform(mass)
        result['M2_ball'] = candidates['M2_ball_overlap']
    if name == 'lane_1' or name.endswith('_d4.0'):
        # One ball uses F=mu=0. With several radius-one, mass-one balls
        # separated by >=4, F=0, mu=1/4 makes K-2mu nonnegative inside
        # each ball and nonpositive between balls. The linear price cancels
        # exactly. Sum of the individual rank-one holes attains the value.
        candidates['unit_endpoint'] = C1
        result['analytic_inf'] = C1
    if name == 'uniform_1':
        result['analytic_inf'] = .6*(4*pi/3)**(1/3)
    # This q, summed over components, is PSD with diagonal at most rho^2.
    # D of each LE droplet is exactly 3/2 in unit radius.
    lower = sum((1.5 if name.startswith('droplets') or name=='adversarial_overlap'
                 else h.D/max(1., h.N))*w for h,w in zip(b.shells,b.copies))/b.I
    result['component_q_estimate'] = lower
    result['branch'] = min(candidates, key=candidates.get)
    result['best'] = min(candidates.values())
    if 'analytic_inf' in result:
        result['best'] = result['analytic_inf']
        result['branch'] = 'unit_endpoint'
    result['minus_PS'] = result['best']-PS
    result['min_including_prior_M1'] = min(result['best'], float(PREVIOUS))
    return result


def suite(mellin, variation, runs):
    results = {}
    for name, build in cases(runs):
        start = time.monotonic()
        multi = name.startswith('droplets') or name=='adversarial_overlap'
        cloud = name == 'adversarial_cloud'
        coarse = solve_case(name, build(30 if cloud else 48), mellin, variation, 112, 10, True)
        n = 64 if cloud else (96 if multi else 112)
        fine = solve_case(name, build(n), mellin, variation, 240, 18, False)
        gap = fine['joint']['residual_to_box_tangent']
        delta = fine['best']-coarse['best']
        print(f'{name:25s} {coarse["best"]:.9f} {fine["best"]:.9f} '
              f'{fine["minus_PS"]:+.8f} {delta:+.7f} {gap:.2g} '
              f'{fine["joint"]["status"]} {fine["branch"]} {time.monotonic()-start:.1f}s', flush=True)
        results[name] = dict(coarse=coarse, fine=fine, change=delta)
    return results


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--reuse-search', action='store_true')
    args = p.parse_args()
    print('WP-A2', 'C_PS', repr(PS), 'C1', C1, 'affinity', sorted(os.sched_getaffinity(0)),
          'numpy', np.__version__, 'scipy', scipy.__version__, flush=True)
    with engine():
        f, v = Mellin(), Variation()
        calibration = f.calibration()
        print('M1 calibration', calibration, 'M2 B', v.B, 'threshold', threshold()['T'], flush=True)
        path = HERE/'search.json'
        if args.reuse_search:
            runs = json.loads(path.read_text())
        else:
            runs = search(f, v)
            dump(path, runs)
        print('name                      coarse      fine       fine-PS    fine-coarse '
              'joint_tangent_gap optimizer_status branch elapsed', flush=True)
        records = suite(f, v, runs)
    scores = {k:r['fine']['best'] for k,r in records.items()}
    worst = max(scores, key=scores.get)
    out = dict(classification='UNDECIDED', PS_formula='(1174/1000)*(3/4)*(6/pi)^(1/3)',
               PS_float=PS, C1_reference=C1, lane_first_zero=ZERO,
               prior_continuum_M1=str(PREVIOUS), prior_minus_PS=float(PREVIOUS)-PS,
               M1_c0=C0, M1_alpha=ALPHA, M1_calibration=calibration,
               M1_table_max_u=f.max_u, M1_table_max_minus_log_theta=f.max_x,
               M2_upper=number(M2['fraction_verification']['C_upper']),
               M2_B_numeric=v.B, M2_contrast_theorem=threshold(),
               absolute_scope='Floating quadrature. Neither a continuum upper certificate nor '
                              'an obstruction. The rational contrast bound uses the prior M2 certificate.',
               dictionary=dict(joint='lambda M1 + eta M2 at component I/N, independently blocked '
                                     'by center, nonnegative price per radial node. Jensen over '
                                     'posterior labels in overlap. For M1 use estimated spectral contact '
                                     'capped by original c0. original_contact_same_fit reprices unshrunk.',
                               box='lambda in [0,3.1], eta in [0,4], mu in [0,4 max(a)]',
                               tangent='Support-plane gap only for boxed interpolated joint objective.',
                               spectral='Separate centered Coulomb completion with optimized scalar contact.',
                               component_q='sum rho_i tensor rho_i / max(1,N_i). Quadrature estimate.',
                               modes='Legendre blocks plus Bessel tail. Numerical Nyström, no intervals.',
                               atomic='Exponential, Gaussian and power cusp on unit ball with sharp cutoff.',
                               endpoints='Unit-mass and separated unit droplets use analytic endpoint.',
                               overlap='d in support radii, pair lenses only. Variance uses M2 H_s.',
                               search='Differential evolution on restricted minimax. No global optimum claim.'),
               count=len(records), worst=worst, worst_score=scores[worst],
               worst_minus_PS=scores[worst]-PS, above_PS=[k for k in scores if scores[k]>PS],
               search=runs, results=records, global_map_proof='not_established',
               all_kernel_obstruction='not_established',
               peak_rss_kib=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    dump(HERE/'summary.json', out)
    print('UNDECIDED', len(records), 'cases. Highest restricted score', worst, scores[worst],
          'above', out['above_PS'], 'prior global cap', float(PREVIOUS), flush=True)


if __name__ == '__main__':
    main()
