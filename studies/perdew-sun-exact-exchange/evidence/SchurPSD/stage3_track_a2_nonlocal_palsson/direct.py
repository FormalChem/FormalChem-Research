"""Importance integration of the intact 3D M1 joint functional, no label Jensen.

For the original M1 profile h let H=int u h(u)du. Draw x from rho^(4/3)/I,
direction uniformly, and u from u h(u)/H. With y=x+u direction/a(x),
v=a(y)|x-y| and t=min(a,b)/max(a,b), the pair term divided by I is

  4 pi H E[t^3 (1 + 2dF - mu_x d - mu_y d)_+ /
                 ( h(max(u,v)) + t^6 h(min(u,v)) )].

This follows by symmetrizing the ordered sampling density. Nonnegative
increments to alpha*a retain the prior M1 support and ratio <= 1 in exact
arithmetic. No clipping at 1 in the numerical evaluation. A posterior
weight changes a mixture of single-component fourth powers to rho^(4/3).
"""
from itertools import product

import numpy as np
from scipy.integrate import cumulative_simpson
from scipy.optimize import minimize
from scipy.stats import qmc

from densities import lane_rho
from kernels import ALPHA, C0, M1, number, m2_phi

KNOTS = np.array(list(map(number, M1['knots'])))
H = np.array(list(map(number, M1['h'])))
SLOPE = np.diff(H)/np.diff(KNOTS)
CUM = np.r_[0., np.cumsum(np.diff(KNOTS)*(
    (2*KNOTS[:-1]+KNOTS[1:])*H[:-1] + (KNOTS[:-1]+2*KNOTS[1:])*H[1:])/6)]
BINS = np.array([.12, .3, .55, .8])


def draw_u(v):
    p = v*CUM[-1]
    k = np.searchsorted(CUM, p, side='right')-1
    a, b = KNOTS[k], KNOTS[k+1]
    lo, hi = a, b
    for _ in range(34):
        x = .5*(lo+hi)
        delta = x-a
        val = CUM[k]+delta*(a*H[k]+delta*(.5*(H[k]+a*SLOPE[k])+delta*SLOPE[k]/3))
        lo, hi = np.where(val<p, x, lo), np.where(val<p, hi, x)
    return .5*(lo+hi)


def direction(q):
    z, phi = 2*q[:, 0]-1, q[:, 1]*(2*np.pi)
    r = np.sqrt(1-z*z)
    return np.stack([r*np.cos(phi), r*np.sin(phi), z], axis=1)


def centers(count, d):
    if count == 8:
        return d*np.array(list(product([0, 1], repeat=3)))
    return d*np.array([[0., 0., 0.], [1., 0., 0.], [.5, np.sqrt(3)/2, 0.],
                       [.5, np.sqrt(3)/6, np.sqrt(2/3)]])[:count]


class Mixture:
    def __init__(self, count, d, cloud_params=None):
        self.centers = centers(count, d)
        self.radii, masses = np.ones(count), np.ones(count)
        r = self.r = np.linspace(0, 1, 16001)
        warp = np.ones((count, len(r)))
        if cloud_params is not None:
            p = np.asarray(cloud_params)
            self.radii = np.exp(np.r_[0., p[:3]])
            masses = np.exp(p[3:7])
            t, u, v = p[7:10]
            c = np.array([[0., 0., 0.], [1., 0., 0.], [t, u, 0.], [.4, .36, v]])
            self.centers = c*p[10]*max((self.radii[i]+self.radii[j])/np.linalg.norm(c[i]-c[j])
                                       for i in range(4) for j in range(i))
            for i in range(4):
                warp[i] = np.exp(np.interp(r, np.linspace(0, 1, 4), [0, p[11+i], p[15], p[16]]))
        rho = lane_rho(r)*warp
        def cumul(data):
            return 4*np.pi*cumulative_simpson(data*r*r, x=r, axis=1, initial=0.)*self.radii[:, None]**3
        self.rho = rho*(masses/cumul(rho)[:, -1])[:, None]
        cdf = cumul(self.rho**(4/3))
        self.cdf = cdf/cdf[:, -1:]
        self.prob = np.cumsum(cdf[:, -1])/np.sum(cdf[:, -1])
        self.I0 = np.sum(cdf[:, -1])
        self.m2_scale = self.I0/masses.sum()
        self.scale = np.cbrt(self.rho.max())

    def density(self, x):
        return np.array([np.interp(np.linalg.norm(x-c, axis=1)/R, self.r, f, right=0.)
                         for c, R, f in zip(self.centers, self.radii, self.rho)])

    def samples(self, f, power, seed, mobile=False):
        z = qmc.Sobol(d=9 if mobile else 7, scramble=True, seed=seed).random_base2(power)
        label = np.searchsorted(self.prob, z[:, 0])
        r = np.empty(len(z))
        for i, cdf in enumerate(self.cdf):
            r[label==i] = np.interp(z[label==i, 1], cdf, self.r)
        x = self.centers[label]+(r*self.radii[label])[:, None]*direction(z[:, 2:4])
        rho = self.density(x)
        a = np.cbrt(rho.sum(axis=0))
        weight = a**4/np.sum(rho**(4/3), axis=0)
        u = draw_u(z[:, 4])
        if mobile:
            # Full support when lambda and both signs of price increments vary.
            replace = z[:, 7] < .5
            u[replace] = -np.log(z[replace, 4]*z[replace, 8])
        y = x+(u/a)[:, None]*direction(z[:, 5:7])
        b = np.cbrt(self.density(y).sum(axis=0))
        bx = np.searchsorted(BINS, a/self.scale)
        row = np.bincount(bx, weights=weight, minlength=len(BINS)+1)/weight.sum()
        keep = b>0
        t = np.minimum(a[keep], b[keep])/np.maximum(a[keep], b[keep])
        v = u[keep]*b[keep]/a[keep]
        u = u[keep]
        U = np.maximum(u, v)
        h = lambda s: np.interp(s, KNOTS, H, right=0.)
        denominator = h(U)+t**6*h(np.minimum(u,v))
        phi = f(t,U)
        residual = 1+phi-ALPHA*(u+v)
        if mobile:
            density = .5*(denominator/CUM[-1]+np.exp(-U)+t**6*np.exp(-np.minimum(u,v)))
            gain = 4*np.pi*weight[keep]*t**3/(weight.sum()*density)
            atom = m2_phi(self.m2_scale*u/a[keep])
            i, j = bx[keep], np.searchsorted(BINS, b[keep]/self.scale)
            def mobile_cost(z):
                lam, eta, delta = z[0], z[1], z[2:]
                excess = residual+lam*phi+eta*atom-u*delta[i]-v*delta[j]
                weights = gain*(excess>0)
                value = (1+lam)*C0+ALPHA+row @ delta+gain @ np.maximum(0.,excess)
                grad = row-np.bincount(i,weights*u,minlength=len(row))-np.bincount(j,weights*v,minlength=len(row))
                return value, np.r_[C0+weights @ phi, weights @ atom, grad]
            return mobile_cost
        multiplier = t**3/denominator
        max_ratio = np.max(multiplier*residual)
        active = residual>0
        gain = 4*np.pi*CUM[-1]*weight[keep][active]*multiplier[active]/weight.sum()
        i, j = bx[keep][active], np.searchsorted(BINS, b[keep][active]/self.scale)
        r, u, v = residual[active], u[active], v[active]

        def cost(delta):
            z = r-u*delta[i]-v*delta[j]
            weights = gain*(z>0)
            value = C0+ALPHA+(row @ delta)+(gain @ np.maximum(0., z))
            grad = row-np.bincount(i, weights*u, minlength=len(row))-np.bincount(j, weights*v, minlength=len(row))
            return value, grad
        return cost, float(max_ratio), float(weight.mean()*self.I0)

    def fit(self, f, power=17):
        train, _, _ = self.samples(f, power, 33211)
        zero = np.zeros(len(BINS)+1)
        res = minimize(train, zero, jac=True, method='L-BFGS-B',
                       bounds=[(0., .002)]*len(zero), options={'ftol':1e-15, 'maxiter':90})
        results = []
        for seed in [13033, 13037, 13043, 13049]:
            cost, ratio, I = self.samples(f, power, seed)
            results.append([cost(zero)[0], cost(res.x)[0], ratio, I])
        free = np.array(results)[:, 1]
        return dict(samples_per_scramble=2**power, seeds=[13033, 13037, 13043, 13049],
                    validation_columns=['rigid', 'nonlocal_prices', 'max_ratio', 'I'],
                    validation=results, mean=free.mean(), spread=np.ptp(free),
                    price_bins=BINS.tolist(), delta=res.x.tolist(), fit_status=int(res.status))

    def fit_mobile(self, f, power=17, expanded=False):
        train = self.samples(f, power, 73103, mobile=True)
        if expanded:
            box = np.array([[-1.,2.1],[0.,4.]]+[[-ALPHA,1.5-ALPHA]]*(len(BINS)+1))
        else:
            box = np.array([[-.005,.005],[0.,.002]]+[[-.005,.005]]*(len(BINS)+1))
        zero = np.zeros(len(box))
        res = minimize(train, zero, jac=True, method='L-BFGS-B', bounds=box,
                       options={'ftol':1e-15, 'maxiter':240, 'maxls':48})
        g = res.jac
        gap = g @ res.x-np.minimum(g*box[:,0],g*box[:,1]).sum()
        scores = []
        for seed in [53051, 53101, 53233, 53327]:
            val = self.samples(f, power, seed, mobile=True)
            scores.append([val(zero)[0], val(res.x)[0]])
        scores = np.asarray(scores)
        return dict(validation_columns=['original_M1','joint'], validation=scores.tolist(),
                    samples_per_scramble=2**power, train_seed=73103, validation_seeds=[53051,53101,53233,53327],
                    mean=scores[:,1].mean(), spread=np.ptp(scores[:,1]), status=int(res.status),
                    weights=[1+res.x[0],res.x[1]], price_increments=res.x[2:].tolist(),
                    scale_m2=self.m2_scale, training_box_gap=gap, box_lambda_minus_one_eta_delta=box.tolist())

