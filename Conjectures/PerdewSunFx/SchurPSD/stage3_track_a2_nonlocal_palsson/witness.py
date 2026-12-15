"""Continuum lower-side PSD probes on the two hardest mass-two droplets.

For the inversion-symmetric density take any odd unit vector field v and

  q(x,y) = rho(x) rho(y) (1 + v(x).v(y))/2.

This has Gram features rho (1,v)/sqrt(2), saturates the diagonal, lies
in [0,rho rho], and has row exactly rho since int rho=2 and int rho v=0.
Consequently every PSD test including its own contact term is satisfied.
The spatial components are signed. v=sign(z) e_z gives a two-cell partition.
Only the energy is approximated, by an independent multipole expansion.
"""
import json
import resource
import numpy as np
from scipy.optimize import minimize
from scipy.special import roots_legendre, eval_legendre, lpmv

from densities import lane_rho
from kernels import HERE
from run import dump
from variation import PS


def profile(d, n, na, ell_max):
    # z is cosine of polar angle in the upper hemisphere. Reflect across
    # the equator by oddness for v_z, evenness for |v_transverse|.
    r = (np.arange(n)+.5)*(1+d/2)/n
    z, w = roots_legendre(na)
    z, w = (z+1)/2, w/2
    def atom(offset):
        dist = np.sqrt(r[:, None]**2+offset**2-2*r[:,None]*offset*z)
        return lane_rho(np.minimum(1.,dist))
    rho = atom(d/2)+atom(-d/2)
    mass = (4*np.pi*r*r*(1+d/2)/n)[:, None]*rho*w
    I = np.sum(mass*np.cbrt(rho))
    hi = np.maximum(r[:,None], r)
    t = np.minimum(r[:,None], r)/hi
    even = np.arange(0,ell_max+1,2)
    odd = even+1
    def op(ell):
        K = np.array([t**k/hi for k in ell])
        # Remove the leading midpoint bias from the first-derivative jump
        # -(2l+1)/r^2 at coincident radii. Endpoint data vanish.
        i = np.arange(n)
        K[:,i,i] -= (2*ell[:,None]+1)*(1+d/2)/(12*n*r*r)
        return K
    p0 = eval_legendre(even[:,None], z)
    p1 = eval_legendre(odd[:,None], z)
    p2 = lpmv(1, odd[:,None], z)/np.sqrt((odd*(odd+1))[:,None])
    a0 = p0 @ mass.T
    scalar = np.sum(a0*(op(even) @ a0[:,:,None])[:,:,0])
    kernel = op(odd)
    # Angular tilt sin/cos parameterized on a low-degree tensor basis.
    x = r[:,None]/(1+d/2)
    basis = np.array([(2*x-1)**i*(2*z-1)**j for i in range(3) for j in range(3)])
    def energy(par):
        if par is None:
            vz, vt = np.ones_like(mass), np.zeros_like(mass)
        else:
            tilt = np.tensordot(par, basis, axes=1)
            u = np.sqrt(1-z*z)/z*np.exp(tilt)
            vz, vt = 1/np.hypot(1,u), u/np.hypot(1,u)
        a = p1 @ (mass*vz).T
        b = p2 @ (mass*vt).T
        f = (kernel @ a[:,:,None])[:,:,0]
        g = (kernel @ b[:,:,None])[:,:,0]
        val = (scalar+np.sum(a*f)+np.sum(b*g))/(4*I)
        da = -vz*vt*vt
        db = vt*vz*vz
        deriv = mass*(da*(f.T @ p1)+db*(g.T @ p2))/(2*I)
        return -val, -np.sum(basis*deriv,axis=(1,2))
    partition = -energy(None)[0]
    runs = []
    for start in [0., -3.]:
        opt = minimize(energy, np.r_[start,np.zeros(8)], jac=True, method='L-BFGS-B',
                       bounds=[(-12,4)]+[(-3,3)]*8, options={'ftol':1e-13, 'gtol':1e-9})
        runs.append(dict(energy=-opt.fun, parameters=opt.x.tolist(), status=int(opt.status)))
    best = max([partition]+[r['energy'] for r in runs])
    return dict(n=n, polar=na, max_l=int(odd[-1]), d=d, mass=mass.sum(), I=I,
                partition=partition, signed_fits=runs, best=best, minus_PS=best-PS)


def main():
    data = json.loads((HERE/'summary.json').read_text())
    data['witness_scope'] = ('q=rho rho (1+v.v)/2, odd unit vector, two equal LE droplets, '
                             'exact Gram, diagonal, product and row constraints; numerical energy only')
    for key,d in [('adversarial_overlap',data['search']['overlap']['selected'][0]),
                  ('droplets_2_d1.1',1.1), ('droplets_2_d2.0',2.)]:
        levels = [profile(d,*p) for p in [(96,48,30),(192,80,62),(320,120,94)]]
        row = data['results'][key]
        row['signed_q'] = levels
        print('signed Gram q midpoint corrected', key, 'energy', [float(r['best']) for r in levels],
              'last minus PS', levels[-1]['minus_PS'], 'mass', levels[-1]['mass'],flush=True)
    data['peak_rss_kib'] = max(data['peak_rss_kib'], resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    dump(HERE/'summary.json',data)


if __name__ == '__main__':
    main()
