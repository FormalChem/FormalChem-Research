"""Second quadratures, unlabelled 3D estimates and analytic subcases."""
import json
from math import exp, pi
import resource

import numpy as np
from scipy.integrate import quad
from scipy.special import gamma, gammainc

from classes import lane_certificate
from direct import Mixture
from engine import engine
from kernels import HERE, Mellin
from run import cases, dump
from spectrum import angular_modes
from variation import PS, PREVIOUS, ps_interval


def atomic_endpoint(name):
    """N=1: exact mass formulas, D by one-dimensional adaptive integration."""
    k, b, p = {'gaussian_1': (36., 0., 2.), 'exponential_1': (26., 0., 1.),
               'cusp_1': (24., .8, 1.)}[name]
    def moment(r, power):
        v = (3-power*b)/p
        return 4*pi*gamma(v)*gammainc(v, k*power*r**p)/(p*(k*power)**v)
    N = moment(1., 1.)
    I = moment(1., 4/3)*N**(-4/3)
    def integrand(r):
        return 4*pi*r**(1-b)*exp(-k*r**p)*moment(r, 1.)/(N*N*I)
    return quad(integrand, 0., 1., epsabs=1e-13, epsrel=1e-13)


def replay(b, coarse, joint, mellin):
    """Interpolate the previously fitted prices and recompute on denser nodes."""
    eig = [angular_modes(s, mellin, 108, 24) for s in b.shells]
    prices = [np.interp(s.r, old.r, joint['mu'][off-2:off-2+len(old.r)])
              for s,old,off in zip(b.shells,coarse.shells,coarse.offsets)]
    fit = np.r_[joint['weights'], np.concatenate(prices)]
    out, _ = b.joint(mellin, 360, start=fit, replay=True, contact=max(z['c'] for z in eig))
    out['nodes'] = len(b.shells[0].m)
    out['spectra'] = eig
    out['minus_fit'] = out['value']-joint['value']
    return out


def refine(data, f):
    data['PS_decimal_from_pi_bracket'] = ps_interval()
    data['PS_float'] = PS
    data['prior_minus_PS'] = float(PREVIOUS)-PS
    data['lane_theorem'] = lane_certificate()
    print('Exact PS bracket from archived pi', ps_interval(), flush=True)
    print('Scaled LE', data['lane_theorem'], flush=True)
    runs = data['search']
    screens = {}
    for name, build in cases(runs):
        row = data['results'][name]
        for fit in [row['fine'], row['coarse']]:
            fit['minus_PS'] = fit['best']-PS
            if 'analytic_inf' in fit:
                fit['component_q_quadrature'] = fit.get('component_q_quadrature', fit['component_q_estimate'])
                fit['component_q_estimate'] = fit['analytic_inf']
        fine = row['fine']
        score = fine['best']
        if name in ['gaussian_1', 'exponential_1', 'cusp_1']:
            value, error = atomic_endpoint(name)
            row['unit_endpoint'] = dict(value=value, quad_abs_error=error)
            score = value
        if name in ['lane_64', 'adversarial_log_spline', 'adversarial_lane_warp','adversarial_cloud']:
            cloud = name=='adversarial_cloud'
            high = replay(build(96 if cloud else 160), build(fine['radial_nodes'][0]),
                          fine['joint'], f)
            row['price_replay'] = high
            score = high['value']
            print('price_replay', name, score, 'shift', high['minus_fit'], flush=True)
        mixture = None
        if name == 'adversarial_cloud':
            mixture = Mixture(4, 1., runs['cloud']['selected'])
        if name == 'adversarial_overlap':
            mixture = Mixture(2, runs['overlap']['selected'][0])
        if name.startswith('droplets_'):
            count, d = name.split('_')[1:]
            if float(d[1:]) < 2.:
                mixture = Mixture(int(count), float(d[1:]))
        if mixture is not None:
            direct = mixture.fit(f)
            row['direct_M1'] = direct
            split = [build(n).split_spec() for n in [96, 192]]
            row['split_spectral_96_192'] = split
            score = min(score, direct['mean'], split[-1]['value'])
            print('3D', name, 'M1', direct['mean'], 'spread', direct['spread'],
                  'split', [z['value'] for z in split], flush=True)
        row['screen_score'] = score
        row['screen_minus_PS'] = score-PS
        screens[name] = score
    data['dictionary']['refinement'] = (
        'screen_score uses adaptive N=1 atomic endpoint and higher-resolution price replay '
        'where present, then takes the lower estimate from full-density M1 importance '
        'quadrature and independently compressed component spectral contacts. Scramble '
        'spread is a diagnostic, not a certified error interval.')
    for field in ['worst','worst_score','worst_minus_PS','above_PS']:
        if field in data:
            data['before_refinement_'+field] = data.pop(field)
    worst = max(screens, key=screens.get)
    data['screen_worst'] = worst
    data['screen_max'] = screens[worst]
    data['screen_max_minus_PS'] = screens[worst]-PS
    data['screen_above_PS'] = [k for k,v in screens.items() if v>PS]
    data['fine_fit_limits'] = [k for k,z in data['results'].items() if z['fine']['joint']['status']]
    data['search_evaluations'] = sum(r['nfev'] for r in runs.values())
    data['global_map_proof'] = 'not_established'
    data['peak_rss_kib'] = max(data['peak_rss_kib'], resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    print('UNDECIDED cases', len(screens), 'above', data['screen_above_PS'],
          'max', worst, screens[worst], 'excess', screens[worst]-PS,
          'fine fit limits', data['fine_fit_limits'], flush=True)
    dump(HERE/'summary.json', data)


if __name__ == '__main__':
    with engine():
        refine(json.loads((HERE/'summary.json').read_text()), Mellin())
