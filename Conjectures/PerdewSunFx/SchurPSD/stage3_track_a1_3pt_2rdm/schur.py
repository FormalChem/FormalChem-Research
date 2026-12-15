"""Same pair functional in all stages. The weight variable is theta^3 times
the archived LP price. At u=0 this is only the dual endpoint constraint's
shadow price. All noncontact moments use zero physical mass there.
The complete real radial Fourier compression includes contact. A real
symmetric form on this space tests complex vectors as well.
"""
from pathlib import Path
from fractions import Fraction as F
import json
import sys

import numpy as np
from scipy.sparse import vstack

BASE = Path(__file__).resolve().parent.parent
CERT = BASE / "m1_cert_10938"
M1 = BASE / "m1_beyond"
ARCH = M1 / "multiscale_obstruction"
sys.path[:0] = [str(CERT), str(ARCH)]
from build_cert_10938 import design, hats, modulation
from dual_from_cuts import Annuli
from certify_m1_mellin import PI_HI, atan_bounds, parse


def rational_vector(x):
    return np.array([float(parse(s)) for s in x])


class Schur:
    def __init__(self):
        spec = json.loads((CERT / "m1_mellin_certificate.json").read_text())
        self.k, self.p, self.y = [rational_vector(spec[key]) for key in ("knots", "p", "y")]
        k, h = [[parse(v) for v in spec[key]] for key in ("knots", "h")]
        alpha = parse(spec["alpha"])
        assert h[-1] == k[0] == 0 and min(h) >= 0 and alpha >= 0
        assert all(i < j for i, j in zip(k, k[1:]))
        self.bank = []
        costs = []
        for b in spec["blocks"]:
            vals = np.array([rational_vector(row) for row in b["factors"]])
            self.bank.append((["E", "Y"].index(b["kind"]), b["mod"], vals))
            costs.extend([parse(row[0])**2 for row in b["factors"]])
        assert sum(costs) == parse(spec["c0"])
        payment = sum((b-a)*((2*a+b)*f+(a+2*b)*g)/6
                      for a, b, f, g in zip(k, k[1:], h, h[1:]))
        exact = alpha + sum(costs) + 4*PI_HI*payment
        q = F(1093740834191, 10**12)
        ps = F(1174, 1000)
        lo5, hi5 = atan_bounds(5)
        lo239, hi239 = atan_bounds(239)
        pi_lo = 16*lo5 - 4*hi239
        assert 3 < pi_lo < 16*hi5 - 4*lo239 < PI_HI
        assert exact <= q and 32*pi_lo*exact**3/81 > ps**3
        self.exact = dict(source="prior_archived_m1_cert_10938",
                          objective=str(exact), ceiling=str(q), contact=str(sum(costs)),
                          F_x_cube_lower=str(32*pi_lo*exact**3/81),
                          target_cube=str(ps**3), blocks=len(self.bank), factors=len(costs),
                          interval_sweep="archived m1_cert_10938/RESULT.txt, not_run here")
        self.embedding = np.array([alpha, *h[:-1], *([1]*len(costs))], float)
        hc = np.zeros_like(self.k)
        a, b = self.k[:-1], self.k[1:]
        hc[:-1] += 4*np.pi*(b-a)*(2*a+b)/6
        hc[1:] += 4*np.pi*(b-a)*(a+2*b)/6
        self.cost = np.r_[1., hc[:-1], np.array(costs, float)]
        assert abs(self.embedding @ self.cost - float(exact)) < 2e-14

    def rows(self, t, u):
        """Return A such that A @ energy <= cost. Dual demands A.T @ z >= 1."""
        rays = []
        for start in range(0, len(t), 512):
            sl = slice(start, start+512)
            ts = t[sl]
            table, norm = design(self.p, self.y, ts, u[sl])
            block = []
            for kind, name, raw in self.bank:
                # design divides by feature norms and theta^2; undo the former.
                w = raw * norm[kind]
                gram = (w[:, :, None]*w[:, None, :]).reshape(len(w), -1)
                block.append((-modulation(name, ts)/ts)*(gram @ table[kind]))
            rays.append(np.vstack(block))
        cap = (hats(u, self.k)[:, :-1]/t[:, None]**3
               + hats(t*u, self.k)[:, :-1]*t[:, None]**3)
        return np.vstack(((1+t)*u, cap.T, np.hstack(rays)))


def atoms():
    raw = np.genfromtxt(ARCH / "lp_atoms.csv", delimiter=",", skip_header=1,
                        usecols=(0, 1, 2), unpack=True)
    t, u, price = raw
    pos = u > 0
    return t[pos], u[pos], (price*t**3)[pos], float((price*t**3)[~pos].sum())


def cartesian(t, u):
    return np.repeat(t, len(u)), np.tile(u, len(t))


class Spectrum:
    """Common piecewise constant annuli with an optional extra direction drawn
    from the 512-bin space. All mixed matrix entries, including its cross
    terms, are retained by congruence. Construction uses the archived analytic
    primitives for an annulus, never samples the Fourier transform at centers.
    """
    def __init__(self, t, u, n, augment=True):
        z = np.load(ARCH / "archived_spectrum.npz")
        self.edges = z["edges"]
        self.ref = z["worst_vector"]
        fine = Annuli(self.edges, False)
        self.ann = fine
        ids = np.round(np.linspace(0, fine.n-1, n+1)).astype(int)
        self.ids = ids
        if n == fine.n-1:
            self.project = None
        else:
            mat = np.zeros((fine.n, n+1))
            mat[0, 0] = 1
            for j, (a, b) in enumerate(zip(ids, ids[1:])):
                v = fine.norm[a:b]
                mat[a+1:b+1, j+1] = v/np.linalg.norm(v)
            if augment:
                r = self.ref - mat @ (mat.T @ self.ref)
                mat = np.column_stack([mat, r/np.linalg.norm(r)])
            self.project = mat
        assert np.all(np.diff(t) >= 0)
        self.x = vstack([fine.design(th, u[t == th]) for th in np.unique(t)],
                        format="csr").multiply((1/t**3)[:, None]).tocsr()

    def matrix(self, e):
        H = np.asarray(self.x.T @ e).reshape(self.ann.n, self.ann.n)
        H = (H+H.T)/2
        H[0, 0] += 1
        return H

    def compressed(self, H):
        V = self.project
        return H if V is None else V.T @ H @ V

    def lift(self, vec):
        return vec if self.project is None else self.project @ vec

    def rays(self, v):
        gram = (v[:, :, None]*v[:, None, :]).reshape(len(v), -1)
        return -(self.x @ gram.T).T, v[:, 0]**2

def archived_check():
    t, u, e, ghost = atoms()
    s = Spectrum(t, u, 512)
    H = s.matrix(e)
    eig = np.linalg.eigvalsh(H)
    assert abs(eig[0] - s.ref@H@s.ref) < 1e-10
    return dict(positive_count=len(e), zero_radius_formal_price=ghost,
                energy=float(e.sum()), H_min=float(eig[0]),
                negative_count=int(sum(eig < -1e-10)),
                H_min_homogeneous=float(np.linalg.eigvalsh(H[1:, 1:])[0]))

