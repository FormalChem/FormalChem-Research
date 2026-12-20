"""Density-difference remainder, finite-ball check and exact threshold arithmetic.

For N=int rho, I=int rho^(4/3), Q=int rho^2 finite, take any s>0 and
F=sum_j s w_j sinc(k_j s d), mu=alpha s, c0=0. Each sinc is an angular
average of plane-wave Gram kernels. Then J=alpha s N+int rho(x)rho(y) H_s
with H_s from Variation below. In particular H_s>=0, int H_s=B/s^2.
The density-difference identity follows by expanding a square. It is
independent of any many-particle overlap assumption.
"""
from fractions import Fraction as Q
from decimal import Decimal, localcontext
from math import pi

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

from kernels import ALPHA2, K, W, M2, number

C1 = 1.0918171857861902
PREVIOUS = Q(1093740834191, 10**12)
PI_HI = Q(M2['pi_hi'])
A = Q(M2['alpha'])
B_HI = Q(M2['fraction_verification']['C_upper'])-A


def ps_interval():
    with localcontext() as context:
        context.prec = 56
        def value(pi_bound):
            cube = Q(1174, 1000)**3*81/(32*pi_bound)
            return (Decimal(cube.numerator)/Decimal(cube.denominator))**(Decimal(1)/3)
        return [str(value(PI_HI)), str(value(Q(M2['pi_lo'])))]


PS = float(ps_interval()[1])


def threshold():
    """If N^2 int rho^2 <= T I^3, take s^3=2 B_hi int rho^2/(alpha N).
    Ignoring the nonnegative remainder gives J^3/I^3 <= 27 alpha^2 B_hi T/4.
    """
    cube = Q(1174, 1000)**3*81/(32*PI_HI)
    limit = 4*cube/(27*A*A*B_HI)
    t = Q(int(limit*10000), 10000)
    bound = 27*A*A*B_HI*t/4
    gap = Q(1174, 1000)**3 - bound*32*PI_HI/81
    return dict(T=str(t), T_float=float(t), bound_cubed=str(bound),
                upper_approx=float(bound)**(1/3), exact_Fx_cube_slack=str(gap),
                strict=gap>0, pi_upper=str(PI_HI), alpha=str(A), B_upper=str(B_HI))


def q(u):
    return .5-ALPHA2*u+(W/K) @ np.sin(np.multiply.outer(K,u))


def primitive(u):
    u = np.asarray(u)
    out = .5*u-.5*ALPHA2*u*u
    for w, k in zip(W, K):
        out -= (w/k**2)*np.cos(k*u)
    return out


class Variation:
    """With H_s=s [q(s d)/(s d)]_+, integrable and nonnegative,

    int rho(x)rho(y) H_s = B int rho^2/s^2
                            - (1/2) int (rho(x)-rho(y))^2 H_s.
    Integrals of q_+ use disjoint numerical root intervals. No interval claim.
    """
    def __init__(self):
        grid = np.linspace(0, number(M2['R_cut']), 60001)
        y = q(grid)
        idx = np.flatnonzero(y[1:]*y[:-1] < 0)
        roots = [brentq(q, grid[i], grid[i+1], xtol=1e-14) for i in idx]
        self.pos = np.array([0.]+roots).reshape(-1, 2)
        self.B = self.integrate(lambda u: 1.)
        self.base = np.r_[0., np.cumsum(np.diff(primitive(self.pos), axis=1)[:, 0])]

    def integrate(self, overlap):
        return 4*pi*sum(quad(lambda u: u*q(u)*overlap(u), l, h,
                              epsabs=1e-14, epsrel=2e-13)[0] for l, h in self.pos)

    def anti(self, z):
        k = np.searchsorted(self.pos[:, 1], z)
        v = self.base[k]
        good = k < len(self.pos)
        low = self.pos[k[good], 0]
        v[good] += primitive(np.maximum(z[good], low))-primitive(low)
        return v

    def radial(self, b):
        Q2 = b.m @ (b.a**3)
        s = (2*float(B_HI)*Q2/(ALPHA2*b.N))**(1/3)
        H = (self.anti(s*b.hi)-self.anti(s*b.lo))/(s*b.den)
        actual = b.m @ (H @ b.m)
        baseline = self.B*Q2/s**2
        return dict(scale=s, contrast=Q2*b.N**2/b.I**3,
                    without_variation=(ALPHA2*b.N*s+baseline)/b.I,
                    variation=(baseline-actual)/b.I, with_variation=(ALPHA2*b.N*s+actual)/b.I)

    def uniform(self, mass):
        R = (mass*3/(4*pi))**(1/3)
        return ALPHA2+self.integrate(lambda u: (1-3*u/(4*R)+u**3/(16*R**3)) if u<=2*R else 0.)

