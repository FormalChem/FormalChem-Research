"""Floating-point evaluation of the two read-only Schur certificates."""
from fractions import Fraction
import json
from pathlib import Path

import numpy as np
from scipy.interpolate import RectBivariateSpline

HERE = Path(__file__).resolve().parent
M1 = json.loads((HERE.parent / 'm1_cert_10938/m1_mellin_certificate.json').read_text())
M2 = json.loads((HERE.parent / 'm2_ueg/m2_certificate.json').read_text())


def number(x):
    return float(Fraction(x))


ALPHA = number(M1['alpha'])
C0 = number(M1['c0'])
ALPHA2 = number(M2['alpha'])
K, W = np.array([[number(x) for x in pair] for pair in M2['atoms_k_w']]).T
P = np.array(list(map(number, M1['p'])))
Y = np.array(list(map(number, M1['y'])))
BLOCKS = []
for block in M1['blocks']:
    v = np.array([[number(x) for x in row] for row in block['factors']])
    BLOCKS.append((block['kind'], block['mod'], number(block['parameter']), v.T @ v))
LAGUERRE = np.array([[1, 0, 0, 0, 0], [1.5, -1, 0, 0, 0], [3.75, -5, 1, 0, 0],
                     [13.125, -26.25, 10.5, -1, 0], [59.0625, -157.5, 94.5, -18, 1]])


def mellin_slice(t, u):
    """2 t r F_off at fixed scale ratio t and u=max(a,b) r, including equal rates."""
    logt = np.log(t)
    E = np.zeros((1+3*len(P),)*2)
    Ymat = np.zeros((1+len(Y),)*2)
    for kind, mod, w, mat in BLOCKS:
        factor = {'bas': 1., 'cos': np.cos(w*logt), 'gau': np.exp(-w*logt**2)}[mod[:3]]
        if kind == 'E':
            E += factor*mat
        else:
            Ymat += factor*mat
    p, q = P[:, None], P*t*t
    a, b = q/(p+q), p/(p+q)
    s = p*a
    powers = np.zeros((*s.shape, 5))
    for i in range(3):
        for j in range(3):
            powers[:, :, i+j] += E[1+i::3, 1+j::3]*a**i*b**j
    cross = E[0, 1:].reshape(-1, 3) @ LAGUERRE[:3]
    rates = np.r_[P, q, s.ravel()][:, None]
    coeff = np.vstack([cross, cross, powers.reshape(-1, 5) @ LAGUERRE])
    coeff *= (rates/np.pi)**1.5
    z = rates*u**2
    val = coeff[:, 4:5]
    for i in range(3, -1, -1):
        val = val*z + coeff[:, i:i+1]
    A = np.sum(val*np.exp(-z), axis=0)
    rates = np.r_[Y, Y*t]
    B = ((np.tile(Ymat[0, 1:], 2)*rates**2) @ np.exp(-rates[:, None]*u))/(4*np.pi)
    a, b = Y[:, None], Y*t
    rate = np.minimum(a, b).reshape(-1, 1)
    diff = np.abs(a-b).reshape(-1, 1)*u
    phi = np.divide(-np.expm1(-diff), diff, out=np.ones_like(diff), where=diff != 0)
    weights = (Ymat[1:, 1:]*(a*b)**2/(4*np.pi*(a+b))).ravel()
    B += u*(weights @ (np.exp(-rate*u)*phi))
    return 2*(u*A+B)


class Mellin:
    """Quintic table for 2 t r F_off. Calibration uses off-table direct values."""
    def __init__(self):
        x = np.unique(np.r_[np.linspace(0, 3, 211), np.linspace(3, 22, 381)])
        y = np.linspace(0, np.arcsinh(512/.01), 861)
        u = .01*np.sinh(y)
        z = np.stack([mellin_slice(np.exp(-s), u) for s in x])
        self.table = RectBivariateSpline(x, y, z, kx=5, ky=5, s=0)
        self.max_u = self.max_x = 0.

    def __call__(self, t, u):
        self.max_u = max(self.max_u, float(np.max(u)))
        self.max_x = max(self.max_x, float(-np.log(np.min(t))))
        if self.max_x > 22 or self.max_u > 512:
            raise ValueError('Mellin interpolation range exceeded')
        return self.table.ev(-np.log(t), np.arcsinh(u/.01))/t

    def calibration(self):
        u = np.r_[0, np.geomspace(1e-5, 36, 497)]
        ts = np.r_[np.geomspace(.00003, .18, 19), np.linspace(.19, 1., 33)]
        direct = np.stack([mellin_slice(t, u) for t in ts])
        err = ts[:, None]*self(ts[:, None], u) - direct
        h = lambda u: np.interp(u, list(map(number, M1['knots'])), list(map(number, M1['h'])))
        t = ts[:, None]
        residual = t**2*(t*(1-ALPHA*(1+t)*u)+direct) - h(u) - t**6*h(t*u)
        return dict(nodes=len(ts)*len(u), max_abs_error_2trF=float(abs(err).max()),
                    max_abs_error_2trF_u_le_2=float(abs(err[:, u <= 2]).max()),
                    max_signed_M1_majorant_residual=float(residual.max()),
                    c0_from_factors=sum(float(M[0, 0]) for _, _, _, M in BLOCKS))


def m2_phi(u):
    out = np.zeros_like(u)
    for k, w in zip(K, W):
        out += (2*w/k)*np.sin(k*u)
    return out

