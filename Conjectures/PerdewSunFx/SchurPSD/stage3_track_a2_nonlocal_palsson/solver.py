"""Finite convex searches for the lower Schur functional. All values divided by I.

At x in overlapping components use posterior weights p_l=rho_l/rho.
F_off=sum_l p_l(x)p_l(y) F_l, mu=sum_l p_l mu_l. For each direct-sum
contact coefficient c the required diagonal cost is c sum_l rho_l^(4/3)
at most c rho^(4/3). We charge c I in full. Jensen on the positive part
yields the lifted objective evaluated here (equality for disjoint supports).
For a single radial component the only approximation is numerical.
"""
import ctypes as ct
from dataclasses import dataclass
from pathlib import Path

import numpy as np
from scipy.optimize import minimize, minimize_scalar

from kernels import ALPHA, ALPHA2, C0, m2_phi
from spectrum import angular_modes

LIB = None


def load_engine(path):
    global LIB
    LIB = ct.CDLL(str(Path(path).resolve()))
    mat = np.ctypeslib.ndpointer(dtype=np.float64, flags='C_CONTIGUOUS')
    LIB.evaluate.argtypes = [ct.c_int, ct.c_int, mat, mat, ct.c_int, mat, mat, mat]
    LIB.evaluate.restype = ct.c_double


@dataclass
class Shells:
    r: np.ndarray
    m: np.ndarray
    a: np.ndarray

    def __post_init__(self):
        self.N = float(self.m.sum())
        self.I = float(self.m @ self.a)
        self.lo = np.abs(self.r[:, None]-self.r)
        self.hi = self.r[:, None]+self.r
        self.den = 2*self.r[:, None]*self.r
        self.V = (1/np.maximum(self.r[:, None], self.r)) @ self.m
        self.D = .5*(self.m @ self.V)

    def screen(self):
        """Shell potential w_x(y)=min(K,1/R_x); both nonnegative hole deficits.

        t(1-int h) + int_{K<t}(t-K)h + int_{K>t}(K-t)(rho-h).
        Symmetry gains half the integrated Jensen gap between the two orientations.
        """
        def parts(t):
            cut = np.clip(1/np.maximum(t, 1e-100), self.lo, self.hi)
            occupied = (cut**2-self.lo**2)/(2*self.den)
            return occupied, (cut-self.lo)/self.den - t*occupied

        lo, hi = np.zeros_like(self.r), np.full_like(self.r, 2*self.r.max())
        if self.N > 1+1e-12:
            for _ in range(55):
                mid = (lo+hi)/2
                full = parts(1/mid[:, None])[0] @ self.m >= 1
                lo, hi = np.where(full, lo, mid), np.where(full, mid, hi)
            t = 1/hi
        else:
            # For compact mass one, zero is also optimal, even if R is finite.
            t = lo
        m = self.m
        row = .5*m @ (t + parts(t[:, None])[1] @ m)/self.I

        def bare(mu):
            cap, gain = parts(mu[:, None]+mu)
            return m @ (mu+.5*(gain @ m))/self.I, m*(1-cap @ m)/self.I

        sym = bare(.5*t)[0]
        fit = minimize(bare, .5*t, jac=True, method='L-BFGS-B', bounds=[(0, None)]*len(m),
                       options={'ftol': 1e-14, 'gtol': 1e-10, 'maxiter': 180})
        return dict(bathtub=row, symmetrized=sym, orientation_gain=row-sym,
                    free_mu_F_zero=fit.fun, mu_gain=sym-fit.fun,
                    radius_policy='zero_price' if not t.any() else 'finite'), fit.x

    def spectral(self):
        """c I_op >= P a K a P / 2, P perpendicular to g=a in L2(dx).

        Off-diagonal F=(s(x)+s(y)-K)/2, s=(V-2ca-(D-cI)/N)/N.
        Then (c I_op+a F a) a^2=0. Positivity on g^perp suffices since
        <a^2,g>=N. For radial a, l>=1 are dominated by l=1 entrywise
        (min(r,s)/max(r,s))^l / (2l+1). Numerical eigenvalues only.
        """
        g = np.sqrt(self.m/self.a)
        big = np.maximum(self.r[:, None], self.r)
        small = np.minimum(self.r[:, None], self.r)
        B = .5*g[:, None]*g/big
        proj = np.eye(len(g))-np.outer(g, g)/(g @ g)
        l0 = np.linalg.eigvalsh(proj @ B @ proj)[-1]
        l1 = np.linalg.eigvalsh(B*small/(3*big))[-1]
        return max(l0, l1), [l0, l1]

    def spectral_price(self, c):
        return (self.V-2*c*self.a-(self.D-c*self.I)/self.N)/self.N


def cross_panels(left, right, distance, i0, j0, weight):
    """Exact positive-part angle integrals at fixed radial quadrature nodes."""
    r, s = left.r[:, None], right.r
    u, v = np.abs(r-s), r+s
    c = distance
    cuts = np.sort(np.stack([np.zeros_like(u), np.abs(c-u), c+u, np.abs(c-v), c+v]), axis=0)
    L = np.maximum(0, np.minimum(v, c+cuts)-np.maximum(u, abs(c-cuts)))
    factor = weight*left.m[:, None]*right.m/(4*r*s*c)
    rows = []
    for k, delta in enumerate(np.diff(cuts, axis=0)):
        i, j = np.nonzero((delta>0) & ((L[k]>0) | (L[k+1]>0)))
        rows.append(np.stack([i+i0, j+j0, factor[i, j], cuts[k, i, j], cuts[k+1, i, j],
                              L[k, i, j], (L[k+1, i, j]-L[k, i, j])/delta[i, j]], axis=1))
    return np.vstack(rows)


class Problem:
    """Identical components can share a price. Multiplicities count unordered pairs."""
    def __init__(self, shells, copies=None, pairs=(), I=None):
        self.shells = shells
        self.copies = np.ones(len(shells), dtype=int) if copies is None else np.asarray(copies)
        self.N = sum(w*b.N for b, w in zip(shells, self.copies))
        self.I0 = sum(w*b.I for b, w in zip(shells, self.copies))
        self.I = self.I0 if I is None else I
        self.a = np.concatenate([b.a for b in shells])
        self.mass = np.concatenate([b.m*w for b, w in zip(shells, self.copies)])
        self.offsets = 2 + np.cumsum([0]+[len(b.r) for b in shells[:-1]])
        cross = [cross_panels(shells[i], shells[j], c, self.offsets[i], self.offsets[j], w/self.I)
                 for i, j, c, w in pairs]
        self.cross = np.ascontiguousarray(np.vstack(cross) if cross else np.empty((0, 7)))
        self.local = np.concatenate([np.full_like(b.r, b.I/b.N) for b in shells])

    def spec(self):
        spec = [b.spectral() for b in self.shells]
        least_c = max(e[0] for e in spec)

        def cap(c):
            mu = np.maximum(0, np.concatenate([b.spectral_price(c) for b in self.shells]))
            x = np.r_[0., 0., mu]
            cost = LIB.evaluate(0, 0, np.empty(0), np.empty(0), len(self.cross), self.cross,
                                x, np.zeros_like(x))
            return c+self.mass @ mu/self.I+cost

        res = minimize_scalar(cap, bounds=(least_c, max(least_c+.01, 1.1)),
                              method='bounded', options={'xatol': 1e-12})
        value, c = min((res.fun, res.x), (cap(least_c), least_c))
        return dict(value=value, c=c, min_contact=least_c, modes=[e[1] for e in spec])

    def split_spec(self):
        """Independent contacts via ordinary PSD kernels (each has c0=0).

        Compress c_l Id + a_l F_l a_l to cell-average projections P on finer
        and finer partitions of each ball, divide the kernel by a_l(x)a_l(y)
        on the support, and apply the posterior weights. The compressed
        identity contribution is nonnegative pointwise. Its cost in J is
        c_l ||P a_l^2||_2^2 <= c_l I_l. The off-diagonal part converges in
        Hilbert-Schmidt norm before division, hence in L1(rho_l x rho_l)
        afterwards by Cauchy-Schwarz. Thus the infimum is at most this
        limiting split cost, even when one fixed c0 per kernel is required.
        """
        floors = np.array([b.spectral()[0] for b in self.shells])
        def cap(c):
            mu = np.maximum(0, np.concatenate([b.spectral_price(t) for b,t in zip(self.shells,c)]))
            x = np.r_[0., 0., mu]
            cost = LIB.evaluate(0, 0, np.empty(0), np.empty(0), len(self.cross), self.cross,
                                x, np.zeros_like(x))
            contacts = sum(k*b.I*t for k,b,t in zip(self.copies,self.shells,c))
            return (contacts+self.mass @ mu)/self.I+cost
        res = minimize(cap, floors, method='L-BFGS-B', bounds=[(v,None) for v in floors],
                       options={'ftol':1e-14,'gtol':1e-9,'maxls':40})
        return dict(value=res.fun, c=res.x.tolist(), status=int(res.status), floors=floors.tolist())

    def joint(self, mellin, nang, detail=True, start=None, contact=C0, replay=False):
        """Integrate H(d)_+, H=1+2dF-d(mu_i+mu_j), on piecewise linear panels.

        Gradient supports yield a numerical lower bound for this *boxed interpolant*
        only. No implication for other kernels, continuous quadrature or lower q.
        """
        rows, grids = [], []
        for b, w, off in zip(self.shells, self.copies, self.offsets):
            i, j = np.triu_indices(len(b.r))
            wt = w*np.where(i==j, .5, 1)*b.m[i]*b.m[j]/(self.I*b.den[i, j])
            rows.append(np.stack([i+off, j+off, wt], axis=1))
            high = np.maximum(b.a[i], b.a[j])[:, None]
            t = np.minimum(b.a[i], b.a[j])[:, None]/high
            z = np.linspace(0, 1, nang+1)
            d = b.lo[i, j, None]+(b.hi-b.lo)[i, j, None]*(z*(.38+.62*z))
            phi = mellin(t, high*d)
            grids.append(np.stack([d, phi, m2_phi((b.I/b.N)*d)], axis=1))
        table = np.ascontiguousarray(np.concatenate(grids))
        ijw = np.ascontiguousarray(np.vstack(rows))
        del grids
        slope = np.r_[contact, 0., self.mass/self.I]
        upper = np.r_[3.1, 4., 4*self.a.max()*np.ones_like(self.a)]

        def evaluate(x):
            grad = slope.copy()
            f = x @ slope + LIB.evaluate(len(ijw), nang+1, ijw, table,
                                          len(self.cross), self.cross, x, grad)
            return f, grad

        z = np.zeros_like(upper)
        m1 = np.r_[1., 0., ALPHA*self.a]
        m2 = np.r_[0., 1., ALPHA2*self.local]
        init = np.array([evaluate(x)[0] for x in [z, m1, m2]])
        x0 = [z, m1, m2][np.argmin(init)] if start is None else start
        if replay:
            return dict(value=evaluate(x0)[0], original_contact_same_fit=evaluate(x0)[0]+(C0-contact)*x0[0],
                        local_m1=init[1]+C0-contact, panels=nang, contact=contact), x0
        scale = np.r_[.15, .15, np.sqrt(self.I/self.mass)/np.sqrt(len(self.mass))]
        scale = np.minimum(scale, self.a.max()*200)
        def obj(y):
            f, g = evaluate(y*scale)
            return f, g*scale
        res = minimize(obj, x0/scale, jac=True, method='L-BFGS-B',
                       bounds=list(zip(z, upper/scale)), options={
                           'ftol': 5e-15 if detail else 1e-9, 'maxls': 40, 'maxcor': 16,
                           'gtol': 1e-10 if detail else 2e-6, 'maxiter': 420 if detail else 60})
        x = res.x*scale
        f, g = evaluate(x)
        gap = float(g @ x-np.minimum(g, 0) @ upper)
        out = dict(value=f, residual_to_box_tangent=gap, iterations=res.nit,
                   status=int(res.status), weights=x[:2].tolist(), bare_direct=init[0],
                   local_m1=init[1]+C0-contact, local_m2=init[2], contact=contact*x[0],
                   original_contact_same_fit=f+(C0-contact)*x[0],
                   row=float(self.mass @ x[2:]/self.I))
        if detail:
            out['mu'] = x[2:].tolist()
        return out, x

    def solve(self, mellin, nang, detail=True, modes=0):
        spectral = self.spec()
        spectrum = [angular_modes(b, mellin, max(48, modes*5), modes)
                    for b in self.shells] if modes else []
        contact = max((s['c'] for s in spectrum), default=C0)
        joint, _ = self.joint(mellin, nang, detail=detail, contact=contact)
        candidates = {'M1_M2_joint': joint['value'], 'projected_Coulomb': spectral['value']}
        out = dict(N=self.N, I=self.I, overlap_I=self.I-self.I0, spectral=spectral,
                   M1_contact=contact, M1_spectra=spectrum,
                   joint=joint, radial_nodes=[len(b.m) for b in self.shells], panels=nang)
        if len(self.shells)==1 and self.copies[0]==1:
            screen, _ = self.shells[0].screen()
            candidates['F_zero'] = screen['free_mu_F_zero']
            out['screen'] = screen
        out['branch'] = min(candidates, key=candidates.get)
        out['best'] = min(candidates.values())
        return out

