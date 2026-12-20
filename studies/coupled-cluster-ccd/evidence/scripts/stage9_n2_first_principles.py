"""N2 STO-3G first-principles integrals, 2-subinterval degree-7 envelopes,
and positive Cholesky factors L and L^{-T} across R in [1.899, 2.501] a_0.

Run with:
  python3 -B stage9_n2_first_principles.py [--emit-lean]

Audits against PySCF libcint, shell-normalized w46_real_molecules_benchmark,
and Stage 7 CCN2ActiveBridge (R = 2.068 a_0), and replays the exact Lean
integer Taylor-model checker bit-for-bit.
"""
from __future__ import annotations

import os
import sys

for key in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[key] = '1'

import itertools as it
import json
import math
from fractions import Fraction as Q
from functools import cache, reduce
from pathlib import Path
from typing import NamedTuple

import numpy as np
import pyscf
from pyscf import gto
from scipy.linalg import eigh
from scipy.special import hyp1f1

sys.path.insert(0, str(Path(__file__).resolve().parent))
from w46_real_molecules_benchmark import STO3G_TABLES, compute_sto3g_integrals

ROOT = Path(__file__).resolve().parents[1]

# Fixed-point and packed-monomial constants matching CCBeH2Integrals.Packed
D = 1 << 72
B = 1 << 192
H = B // 2
FINE = 10**95

# Exact STO-3G Nitrogen (Z = 7) basis table: shells 0=1s, 1=2s, 2=2p
TABLE = [STO3G_TABLES['N'][sh] for sh in ('1s', '2s', '2p')]
TABLE_Q = [[(Q(str(a)), Q(str(c))) for a, c in sh] for sh in TABLE]

# 10 AOs: N1(1s, 2s, 2px, 2py, 2pz) at z = -R/2, N2(1s, 2s, 2px, 2py, 2pz) at z = +R/2
SHELL = (0, 1, 2, 2, 2, 0, 1, 2, 2, 2)
AXIS = (0, 0, 1, 2, 3, 0, 0, 1, 2, 3)  # 0=s, 1=px, 2=py, 3=pz
SITE = (Q(-1, 2),) * 5 + (Q(1, 2),) * 5

# Exact D2h SAO basis matching stage7_n2_active_mo.py:26-56 verbatim:
#   Ag (0,1,2): 1s+, 2s+, 2pz-
#   B1u (3,4,5): 1s-, 2s-, 2pz+
#   B2u (6, char 6): 2px+
#   B3u (7, char 7): 2py+
#   B2g (8, char 2): 2py-  (py- BEFORE px-!)
#   B3g (9, char 3): 2px-
SAO_NAMES = ('1s+', '2s+', '2pz-', '1s-', '2s-', '2pz+', '2px+', '2py+', '2py-', '2px-')
SAO_DEF = (
    (0, 5, 1),   # 0: Ag  1s+
    (1, 6, 1),   # 1: Ag  2s+
    (4, 9, -1),  # 2: Ag  2pz-
    (0, 5, -1),  # 3: B1u 1s-
    (1, 6, -1),  # 4: B1u 2s-
    (4, 9, 1),   # 5: B1u 2pz+
    (2, 7, 1),   # 6: B2u 2px+
    (3, 8, 1),   # 7: B3u 2py+
    (3, 8, -1),  # 8: B2g 2py-
    (2, 7, -1),  # 9: B3g 2px-
)
IRREP = (0, 0, 0, 5, 5, 5, 6, 7, 2, 3)

A_MAT = np.zeros((10, 10), dtype=int)
for _col, (_i, _j, _sgn) in enumerate(SAO_DEF):
    A_MAT[_i, _col] = 1
    A_MAT[_j, _col] = _sgn

# 2 overlapping subintervals covering [1.899, 2.501] with open margin 0.001 on each side:
#   Sub 0: closed [1.899, 2.205] ⊂ open (1.898, 2.206), center = 2.052, half = 0.154
#   Sub 1: closed [2.195, 2.501] ⊂ open (2.194, 2.502), center = 2.348, half = 0.154
SUBS = (
    (Q(2052, 1000), Q(154, 1000)),
    (Q(2348, 1000), Q(154, 1000)),
)
SUB_CLOSED = ((1.899, 2.205), (2.195, 2.501))
AUDIT_GRID = (1.899, 1.950, 2.068, 2.195, 2.200, 2.205, 2.350, 2.501)

# 9-point integer anchor grid for 0 < T < 52 (covers t = floor(p_mid) < 61).
# Series length uses CCBeH2Integrals.Packed.Series.length (22 if a < 4 else 30).
SERIES_GRID = (
    (3, 2, 2),
    (5, 4, 3),
    (8, 7, 4),
    (12, 11, 5),
    (17, 15, 6),
    (24, 21, 8),
    (33, 29, 10),
    (45, 40, 13),
    (61, 54, 17),
)


# ---------------------------------------------------------------------------
# Exact integer packed polynomial Taylor model & scalar interval arithmetic
# (mirrors CCBeH2Integrals.Packed bit-for-bit)
# ---------------------------------------------------------------------------
@cache
def mask(n: int) -> tuple[int, int]:
    spread = (B**n - 1) // (B - 1)
    return spread * (D - 1), spread * H


def digits(c: int):
    while c:
        rem = (c + H) % B - H
        yield rem
        c = (c - rem) // B


def packed(coeff: list[int]) -> int:
    return sum(v << (192 * i) for i, v in enumerate(coeff))


class Model(NamedTuple):
    n: int
    c: int
    mass: int
    error: int

    @staticmethod
    def from_row(row: list[int], err: int = 0) -> 'Model':
        return Model(len(row), packed(row), sum(map(abs, row)), err)

    def __add__(self, other: 'Model') -> 'Model':
        return Model(max(self.n, other.n), self.c + other.c,
                     self.mass + other.mass, self.error + other.error)

    def __neg__(self) -> 'Model':
        return Model(self.n, -self.c, self.mass, self.error)

    def __sub__(self, other: 'Model') -> 'Model':
        return self + (-other)

    def __mul__(self, other: 'Model') -> 'Model':
        n = self.n + other.n
        prod = self.c * other.c
        m = self.mass * other.mass
        assert m < H, f'mass overflow: {m} >= {H}'
        low, shift = mask(n)
        c = (prod - ((prod + shift) & low)) // D
        e = self.error * (other.mass + other.error) + self.mass * other.error
        return Model(n, c, m // D + n, e // D + 1 + n)

    def tighten(self) -> 'Model':
        assert self.mass < H
        return Model(self.n, self.c, sum(map(abs, digits(self.c))), self.error)

    def fit(self, n: int) -> 'Model':
        row = list(digits(self.c))
        return Model.from_row(row[:n], self.error + sum(map(abs, row[n:])))

    def radius(self) -> int:
        assert self.mass < H
        return self.error + sum(map(abs, digits(self.c)))


class Box(NamedTuple):
    lo: int
    hi: int

    @staticmethod
    def of(q) -> 'Box':
        r = Q(q) * D
        return Box(math.floor(r), math.ceil(r))

    def __add__(self, other: 'Box') -> 'Box':
        return Box(self.lo + other.lo, self.hi + other.hi)

    def __mul__(self, other: 'Box') -> 'Box':
        corners = tuple(a * b for a in self for b in other)
        return Box(min(corners) // D, -(-max(corners) // D))

    def inv(self) -> 'Box':
        assert self.lo > 0
        return Box(D * D // self.hi, -(-D * D // self.lo))

    def sqrt(self) -> 'Box':
        assert self.lo >= 0
        a = math.isqrt(self.hi * D)
        return Box(math.isqrt(self.lo * D), a + int(a * a != self.hi * D))

    def fixed(self) -> Model:
        return Model(1, self.lo, abs(self.lo), self.hi - self.lo)


@cache
def fixed(q) -> Model:
    return Box.of(q).fixed()


# Matches CCIntervalNorm.RatInterval.pi = [314159265358979323846/10^20, 314159265358979323847/10^20]
PI_BOX = Box(
    Box.of(Q(314159265358979323846, 10**20)).lo,
    Box.of(Q(314159265358979323847, 10**20)).hi,
)
INV_PI = PI_BOX.inv()


@cache
def starts(k: int, a: int) -> Box:
    """Exact replay of CCH4PolyEnvelope.Alternating.start at integer a."""
    n = 2 * (18 + 2 * a) + 1
    x, y, u, v = 1, 0, 1, k * n + 1
    for i in reversed(range(n)):
        h, t = (i + 1) * v, (k * i + 1) * a
        x, y, u, v = h + t * y, t * x, t * u, (k * i + 1) * h
    return Box((x - y) * FINE // v, -((y - x - u) * FINE // v))


@cache
def fine(m: int, a: int) -> Box:
    """Exact replay of CCBeH2Integrals.Packed.Series.box."""
    if m < 0:
        return starts(0, a)
    if a == 0:
        return Box(FINE // (2 * m + 1), -(-FINE // (2 * m + 1)))
    if m == 0:
        return starts(2, a)
    b, e = fine(m - 1, a), fine(-1, a)
    return Box(((2 * m - 1) * b.lo - e.hi) // (2 * a),
               -((e.lo - (2 * m - 1) * b.hi) // (2 * a)))


def rescale(v: Box) -> Box:
    return Box(v.lo * D // FINE, -(-v.hi * D // FINE))


@cache
def integer_terms(m: int, a: int, b: int) -> tuple[list[int], int]:
    length = 22 if a < 4 else 30
    terms = []
    for i in range(length):
        f = fine(-1 if m < 0 else m + i, a)
        q = math.factorial(i)
        v = rescale(Box(f.lo * (b**i) // q, -(-f.hi * (b**i) // q)))
        assert 0 <= v.lo and v.hi - v.lo <= 3, (m, a, b, i, v)
        terms.append(v.lo)
    assert sum(terms) <= D, (m, a, b, sum(terms) / D)
    tail = rescale(fine(m, a - b)).hi - sum(terms)
    assert tail >= 0
    return terms, tail


def odd_double_fact(m: int) -> int:
    r = 1
    for k in range(1, 2 * m, 2):
        r *= k
    return r


@cache
def prim_box(s: int, t: int, i: int, j: int) -> Box:
    a, c = TABLE_Q[s][i]
    b, d = TABLE_Q[t][j]
    u = 4 * a * b / (a + b) ** 2
    v = Box.of(c * d) * Box.of(u**3).sqrt().sqrt()
    if s == 2:
        v = v * Box.of(4 * a).sqrt()
    if t == 2:
        v = v * Box.of(4 * b).sqrt()
    return v


@cache
def shell_norm_box(s: int) -> Box:
    tot = Box.of(0)
    for i, j in it.product(range(3), repeat=2):
        v = prim_box(s, s, i, j)
        if s == 2:
            v = v * Box.of(Q(1, 2) / (TABLE_Q[s][i][0] + TABLE_Q[s][j][0]))
        tot = tot + v
    return tot.sqrt().inv()


@cache
def pair_k_box(s: int, t: int, i: int, j: int) -> Box:
    return prim_box(s, t, i, j) * shell_norm_box(s) * shell_norm_box(t)


@cache
def factor_box(rho: Q) -> Box:
    return Box.of(2) * (Box.of(rho) * INV_PI).sqrt()


# ---------------------------------------------------------------------------
# AO symmetry reduction (8-fold + N1<->N2 inversion + x<->y swap)
# ---------------------------------------------------------------------------
def sort4(a: int, b: int, c: int, d: int) -> tuple[tuple[int, int], tuple[int, int]]:
    p1 = (a, b) if a <= b else (b, a)
    p2 = (c, d) if c <= d else (d, c)
    return (p1, p2) if p1 <= p2 else (p2, p1)


def inv_ao(a: int) -> tuple[int, int]:
    return (a + 5) % 10, (-1 if AXIS[a] == 3 else 1)


def swap_xy_ao(a: int) -> int:
    return {2: 3, 3: 2, 7: 8, 8: 7}.get(a, a)


def swap_xy_sao(i: int) -> int:
    return {6: 7, 7: 6, 8: 9, 9: 8}.get(i, i)


def canon_ao(a: int, b: int, c: int, d: int) -> tuple[tuple[tuple[int, int], tuple[int, int]] | None, int]:
    """Return canonical representative in Fin 199 (or None if identically zero) and sign (+1/-1)."""
    axes = (AXIS[a], AXIS[b], AXIS[c], AXIS[d])
    if axes.count(1) % 2 or axes.count(2) % 2:
        return None, 0
    if len({SITE[x] for x in (a, b, c, d)}) == 1 and axes.count(3) % 2:
        return None, 0
    vals_inv = [inv_ao(v) for v in (a, b, c, d)]
    if sort4(*(v for v, _ in vals_inv)) == sort4(a, b, c, d) and math.prod(s for _, s in vals_inv) == -1:
        return None, 0
    best = None
    best_s = 1
    for do_inv in (False, True):
        for do_xy in (False, True):
            vs = [a, b, c, d]
            sgn = 1
            if do_inv:
                nvs = []
                for v in vs:
                    nv, s = inv_ao(v)
                    nvs.append(nv)
                    sgn *= s
                vs = nvs
            if do_xy:
                vs = [swap_xy_ao(v) for v in vs]
            k = sort4(*vs)
            if best is None or k < best:
                best = k
                best_s = sgn
    return best, best_s


def build_ao_reps():
    reps_set = set()
    for a in range(10):
        for b in range(a, 10):
            for c in range(a, 10):
                for d in range(c if c > a else b, 10):
                    r, _ = canon_ao(a, b, c, d)
                    if r is not None:
                        reps_set.add(r)
    reps = sorted(reps_set)
    one_c = [i for i, r in enumerate(reps) if len({SITE[x] for x in (*r[0], *r[1])}) == 1]
    two_c = [i for i, r in enumerate(reps) if len({SITE[x] for x in (*r[0], *r[1])}) == 2]
    assert len(reps) == 199 and len(one_c) == 24 and len(two_c) == 175
    return reps, one_c, two_c


# ---------------------------------------------------------------------------
# Subinterval exact integer Taylor model engine
# ---------------------------------------------------------------------------
class SubEngine:
    def __init__(self, sub_idx: int):
        self.sub_idx = sub_idx
        self.mid, self.half = SUBS[sub_idx]
        self.r_min = self.mid - self.half
        self.R = fixed(self.mid) + fixed(self.half) * Model.from_row([0, D])
        self.R2 = self.R * self.R
        self.R_pows = (fixed(1), self.R, self.R2, self.R2 * self.R, self.R2 * self.R2)

        # Degree-17 geometric hint for 1/R on subinterval, rigorously bounded via |1 - R*u|
        # (since R_min >= 1.898 > 1, 1/R <= 1 so |1/R - u| <= |1 - R*u|).
        q_inv = [int(round(float((Q(1, self.mid) * (-self.half / self.mid) ** k) * D)))
                 for k in range(18)]
        self.inv_r_hint = q_inv
        res_inv = fixed(1) - self.R * Model.from_row(q_inv)
        self.invR = Model.from_row(q_inv, res_inv.radius())
        invR2 = (self.invR * self.invR).fit(18)
        self.invR_pows = {1: self.invR}
        for k in (3, 5, 7, 9):
            self.invR_pows[k] = (self.invR_pows[k - 2] * invR2).fit(18)
        self._aux_cache: dict[tuple[int, Q], Model] = {}
        self._one_cache: dict[tuple[int, int], tuple[Model, Model, Model]] = {}

    def aux_c(self, m: int, c_t: Q) -> Model:
        """Exact Taylor model for exp(-c_t R^2) (m=-1) or boysF m (c_t R^2) (m=0..4)."""
        key = (m, c_t)
        if key in self._aux_cache:
            return self._aux_cache[key]
        if c_t == 0:
            res = rescale(fine(m, 0)).fixed()
        elif c_t * self.r_min * self.r_min >= 52:
            if m < 0:
                res = Model(1, 0, 0, 1)  # 0 <= exp(-T) <= 1/D
            else:
                coeff_box = (Box.of(Q(odd_double_fact(m), 2**(m + 1))) *
                             (PI_BOX * Box.of(c_t**(2 * m + 1)).inv()).sqrt())
                prod = coeff_box.fixed() * self.invR_pows[2 * m + 1]
                res = prod._replace(error=prod.error + 1)
        else:
            p = fixed(c_t) * self.R2
            n = ((p.c + H) % B - H) // D
            a, b = next((a, b) for bound, a, b in SERIES_GRID if n < bound)
            u = ((fixed(a) - p) * fixed(Q(1, b))).fit(3)
            assert u.mass + u.error <= D, (self.sub_idx, m, c_t, n, a, b, u)
            terms, tail = integer_terms(m, a, b)
            c = 0
            for i, q_lo in enumerate(reversed(terms), 1):
                low, bias = mask(3 * i + 1)
                v = u.c * c
                c = q_lo + (v - ((v + bias) & low)) // D
            length = len(terms)
            res = Model(3 * length + 1, c, 2 * D, length * (100 + 2 * u.error) + tail)
        self._aux_cache[key] = res
        return res

    def one_ao(self, a: int, b: int) -> tuple[Model, Model, Model]:
        key = (a, b)
        if key in self._one_cache:
            return self._one_cache[key]
        sa, sb = SHELL[a], SHELL[b]
        xa, xb = AXIS[a], AXIS[b]
        za, zb = SITE[a], SITE[b]
        s_tot = t_tot = v_tot = fixed(0)
        for i, j in it.product(range(3), repeat=2):
            al, be = TABLE_Q[sa][i][0], TABLE_Q[sb][j][0]
            p = al + be
            mu = al * be / p
            zp = (al * za + be * zb) / p
            c_exp = mu * (za - zb) ** 2
            radial = pair_k_box(sa, sb, i, j).fixed() * self.aux_c(-1, c_exp)
            arg = fixed(c_exp) * self.R2
            inv2p = Q(1, 2) / p
            # Overlap & kinetic
            if xa == 0 and xb == 0:
                ov = radial
                ke = radial * fixed(mu) * (fixed(3) - fixed(2) * arg)
            elif (xa == 1 and xb == 1) or (xa == 2 and xb == 2):
                ov = radial * fixed(inv2p)
                ke = ov * fixed(mu) * (fixed(5) - fixed(2) * arg)
            elif xa == 0 and xb == 3:
                ov = radial * (fixed(zp - zb) * self.R)
                ke = ov * fixed(mu) * (fixed(5) - fixed(2) * arg)
            elif xa == 3 and xb == 0:
                ov = radial * (fixed(zp - za) * self.R)
                ke = ov * fixed(mu) * (fixed(5) - fixed(2) * arg)
            elif xa == 3 and xb == 3:
                ov = radial * fixed(inv2p) * (fixed(1) - fixed(2) * arg)
                ke = radial * fixed(inv2p * mu) * (fixed(5) - fixed(16) * arg + fixed(4) * (arg * arg))
            else:
                ov = ke = fixed(0)
            s_tot = s_tot + ov
            t_tot = t_tot + ke

            # Nuclear attraction to N1 (-1/2) and N2 (+1/2), Z = 7
            if (xa in (1, 2) or xb in (1, 2)) and xa != xb:
                continue
            nuc_sum = fixed(0)
            pa, pb = zp - za, zp - zb
            for zc in (Q(-1, 2), Q(1, 2)):
                pc = zp - zc
                c_nuc = p * pc * pc
                if xa == 0 and xb == 0:
                    ang = self.aux_c(0, c_nuc)
                elif (xa == 1 and xb == 1) or (xa == 2 and xb == 2):
                    ang = fixed(inv2p) * (self.aux_c(0, c_nuc) - self.aux_c(1, c_nuc))
                elif xa == 0 and xb == 3:
                    ang = (fixed(pb) * self.R) * self.aux_c(0, c_nuc) - (fixed(pc) * self.R) * self.aux_c(1, c_nuc)
                elif xa == 3 and xb == 0:
                    ang = (fixed(pa) * self.R) * self.aux_c(0, c_nuc) - (fixed(pc) * self.R) * self.aux_c(1, c_nuc)
                elif xa == 3 and xb == 3:
                    f0 = self.aux_c(0, c_nuc)
                    f1 = self.aux_c(1, c_nuc)
                    f2 = self.aux_c(2, c_nuc)
                    c0 = fixed(inv2p) + fixed(pa * pb) * self.R2
                    c1 = -(fixed(inv2p) + fixed((pa + pb) * pc) * self.R2)
                    c2 = fixed(pc * pc) * self.R2
                    ang = c0 * f0 + c1 * f1 + c2 * f2
                else:
                    ang = fixed(0)
                nuc_sum = nuc_sum + ang
            v_tot = v_tot - radial * factor_box(p).fixed() * fixed(7) * nuc_sum
        res = (s_tot, t_tot, v_tot)
        self._one_cache[key] = res
        return res

    def two_ao(self, a: int, b: int, c: int, d: int) -> Model:
        xa, xb, xc, xd = AXIS[a], AXIS[b], AXIS[c], AXIS[d]
        sa, sb, sc, sd = SHELL[a], SHELL[b], SHELL[c], SHELL[d]
        za, zb, zc, zd = SITE[a], SITE[b], SITE[c], SITE[d]
        tot = fixed(0)
        for i, j, k, l in it.product(range(3), repeat=4):
            al, be = TABLE_Q[sa][i][0], TABLE_Q[sb][j][0]
            ga, de = TABLE_Q[sc][k][0], TABLE_Q[sd][l][0]
            p, q = al + be, ga + de
            mu1, mu2 = al * be / p, ga * de / q
            zp, zq = (al * za + be * zb) / p, (ga * zc + de * zd) / q
            c1, c2 = mu1 * (za - zb) ** 2, mu2 * (zc - zd) ** 2
            rho = p * q / (p + q)
            c_t = rho * (zq - zp) ** 2
            k_box = pair_k_box(sa, sb, i, j) * pair_k_box(sc, sd, k, l) * factor_box(rho)
            exp_tm = self.aux_c(-1, c1 + c2)

            pa, pb = zp - za, zp - zb
            qc, qd = zq - zc, zq - zd
            pq = zq - zp
            rp, rq = rho / p, rho / q
            wp, wq = rp * pq, -rq * pq

            def p_mul(P1, P2):
                res = {}
                for (u1, r1), v1 in P1.items():
                    for (u2, r2), v2 in P2.items():
                        res[(u1 + u2, r1 + r2)] = res.get((u1 + u2, r1 + r2), Q(0)) + v1 * v2
                return {kk: vv for kk, vv in res.items() if vv}

            def p_add(P1, P2):
                res = dict(P1)
                for kk, vv in P2.items():
                    nv = res.get(kk, Q(0)) + vv
                    if nv:
                        res[kk] = nv
                    elif kk in res:
                        del res[kk]
                return res

            s11 = {(0, 0): Q(1, 2) / p, (1, 0): -rp / (2 * p)}
            s22 = {(0, 0): Q(1, 2) / q, (1, 0): -rq / (2 * q)}
            s12 = {(1, 0): rho / (2 * p * q)}

            def cov(u1, u2):
                return s11 if (u1 == 0 and u2 == 0) else (s22 if (u1 == 1 and u2 == 1) else s12)

            def wick(legs):
                n = len(legs)
                if n == 0:
                    return {(0, 0): Q(1)}
                if n == 1:
                    return legs[0][1]
                if n == 2:
                    return p_add(p_mul(legs[0][1], legs[1][1]), cov(legs[0][0], legs[1][0]))
                if n == 3:
                    res = p_mul(p_mul(legs[0][1], legs[1][1]), legs[2][1])
                    res = p_add(res, p_mul(legs[0][1], cov(legs[1][0], legs[2][0])))
                    res = p_add(res, p_mul(legs[1][1], cov(legs[0][0], legs[2][0])))
                    res = p_add(res, p_mul(legs[2][1], cov(legs[0][0], legs[1][0])))
                    return res
                res = p_mul(p_mul(legs[0][1], legs[1][1]), p_mul(legs[2][1], legs[3][1]))
                for i0, i1, i2, i3 in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)):
                    res = p_add(res, p_mul(p_mul(legs[i0][1], legs[i1][1]), cov(legs[i2][0], legs[i3][0])))
                    res = p_add(res, p_mul(p_mul(legs[i2][1], legs[i3][1]), cov(legs[i0][0], legs[i1][0])))
                    res = p_add(res, p_mul(cov(legs[i0][0], legs[i1][0]), cov(legs[i2][0], legs[i3][0])))
                return res

            lx = [(0, {}) for x in (xa, xb) if x == 1] + [(1, {}) for x in (xc, xd) if x == 1]
            ly = [(0, {}) for x in (xa, xb) if x == 2] + [(1, {}) for x in (xc, xd) if x == 2]
            lz = []
            if xa == 3:
                lz.append((0, {kk: vv for kk, vv in (((0, 1), pa), ((1, 1), wp)) if vv}))
            if xb == 3:
                lz.append((0, {kk: vv for kk, vv in (((0, 1), pb), ((1, 1), wp)) if vv}))
            if xc == 3:
                lz.append((1, {kk: vv for kk, vv in (((0, 1), qc), ((1, 1), wq)) if vv}))
            if xd == 3:
                lz.append((1, {kk: vv for kk, vv in (((0, 1), qd), ((1, 1), wq)) if vv}))

            poly = p_mul(p_mul(wick(lx), wick(ly)), wick(lz))
            by_u: dict[int, list[tuple[int, Q]]] = {}
            for (du, dr), vv in poly.items():
                by_u.setdefault(du, []).append((dr, vv))
            ang = fixed(0)
            for du in sorted(by_u):
                coeff_tm = fixed(0)
                for dr, vv in sorted(by_u[du]):
                    coeff_tm = coeff_tm + fixed(vv) * self.R_pows[dr]
                ang = ang + coeff_tm * self.aux_c(du, c_t)
            tot = tot + (k_box.fixed() * exp_tm) * ang
        return tot

    def sao_1e(self, i: int, j: int) -> tuple[Model, Model]:
        """Exact SAO overlap and core Hamiltonian entry (exploiting N1<->N2)."""
        if IRREP[i] != IRREP[j]:
            return fixed(0), fixed(0)
        a1, a2, sa = SAO_DEF[i]
        b1, b2, sb = SAO_DEF[j]
        # Sum over (a1, b1), (a1, b2), (a2, b1), (a2, b2)
        s_val = h_val = fixed(0)
        for a, ca in ((a1, 1), (a2, sa)):
            for b, cb in ((b1, 1), (b2, sb)):
                s_ab, t_ab, v_ab = self.one_ao(a, b)
                h_ab = t_ab + v_ab
                if ca * cb > 0:
                    s_val = s_val + s_ab
                    h_val = h_val + h_ab
                else:
                    s_val = s_val - s_ab
                    h_val = h_val - h_ab
        return s_val, h_val


# ---------------------------------------------------------------------------
# Cholesky helper operations (inv, sqrt, invRoot) with Newton hints
# ---------------------------------------------------------------------------
def safe_check(p: Model, center_q: Q = Q(2), rad_q: Q = Q(3, 2)) -> bool:
    """Checks |y - center| <= rad, so y >= center - rad = 1/2."""
    d = (p - fixed(center_q)).tighten()
    return d.radius() * rad_q.denominator <= D * rad_q.numerator


def inv_tm(p: Model, n_deg: int = 18) -> tuple[Model, list[int]]:
    """Newton hint for 1/p on y >= 1/2: |1/y - u| <= 2 * |1 - y*u|."""
    assert safe_check(p), 'pivot below 1/2'
    c0 = next(digits(p.c), 0)
    q = Model.from_row([D * D // c0])
    for _ in range(7):
        q = (q * (fixed(2) - p * q)).fit(n_deg)
        q = q._replace(error=0)
    hint = list(digits(q.c))
    q_row = Model.from_row(hint)
    res = fixed(1) - p * q_row
    err = 2 * res.radius()
    return Model.from_row(hint, err), hint


def sqrt_tm(p: Model, n_deg: int = 18) -> tuple[Model, list[int]]:
    """Newton hint for sqrt(p) on y >= 1/2, u >= 1/2: |sqrt(y) - u| <= |y - u^2|."""
    assert safe_check(p), 'pivot below 1/2'
    c0 = next(digits(p.c), 0)
    q = Model.from_row([math.isqrt(c0 * D)])
    for _ in range(7):
        # q <- (q + p/q)/2 using approximate inv
        inv_q, _ = inv_tm(q, n_deg)
        q = ((q + p * inv_q) * fixed(Q(1, 2))).fit(n_deg)
        q = q._replace(error=0)
    hint = list(digits(q.c))
    q_row = Model.from_row(hint)
    assert safe_check(q_row), 'sqrt hint below 1/2'
    # sqrt(y) + u >= 1/sqrt(2) + 1/2 > 1, so |sqrt(y) - u| <= |y - u^2|
    res = p - q_row * q_row
    return Model.from_row(hint, res.radius()), hint


def inv_root_tm(p: Model, n_deg: int = 18) -> tuple[Model, list[int]]:
    """Newton hint for 1/sqrt(p) on y >= 1/2, u >= 1/2: |1/sqrt(y) - u| <= 4*|1 - y*u^2|."""
    assert safe_check(p), 'pivot below 1/2'
    c0 = next(digits(p.c), 0)
    q = Model.from_row([D * D // math.isqrt(c0 * D)])
    for _ in range(7):
        q = (q * (fixed(3) - p * q * q) * fixed(Q(1, 2))).fit(n_deg)
        q = q._replace(error=0)
    hint = list(digits(q.c))
    q_row = Model.from_row(hint)
    assert safe_check(q_row), 'invRoot hint below 1/2'
    res = fixed(1) - (p * q_row) * q_row
    return Model.from_row(hint, 4 * res.radius()), hint


def cholesky_sao(s_mat: dict[tuple[int, int], Model]):
    """Compute exact 3x3 Ag, 3x3 B1u, 1x1 B2u/B3u, 1x1 B2g/B3g Cholesky L and L^{-T}."""
    L_tm: dict[tuple[int, int], Model] = {}
    X_tm: dict[tuple[int, int], Model] = {}
    inv_hints: dict[str, list[int]] = {}
    sqrt_hints: list[list[int]] = [None] * 10
    inv_root_hints: list[list[int]] = [None] * 10

    for name, (i0, i1, i2) in (('Ag', (0, 1, 2)), ('B1u', (3, 4, 5))):
        s00 = s_mat[i0, i0].fit(18)
        s01 = s_mat[i0, i1].fit(18)
        s02 = s_mat[i0, i2].fit(18)
        s11 = s_mat[i1, i1].fit(18)
        s12 = s_mat[i1, i2].fit(18)
        s22 = s_mat[i2, i2].fit(18)

        d0 = s00
        inv_d0, inv_hints[f'{name}_d0'] = inv_tm(d0)
        l10 = (s01 * inv_d0).fit(18)
        l20 = (s02 * inv_d0).fit(18)

        d1 = (s11 - s01 * l10).fit(18)
        inv_d1, inv_hints[f'{name}_d1'] = inv_tm(d1)
        u21 = (s12 - s02 * l10).fit(18)
        l21 = (u21 * inv_d1).fit(18)

        d2 = (s22 - s02 * l20 - u21 * l21).fit(18)

        pivs = (d0, d1, d2)
        sqrts = []
        inv_roots = []
        for idx, dp in zip((i0, i1, i2), pivs):
            sq, sh = sqrt_tm(dp)
            ir, ih = inv_root_tm(dp)
            sqrts.append(sq)
            inv_roots.append(ir)
            sqrt_hints[idx] = sh
            inv_root_hints[idx] = ih

        # L = L_0 * diag(sqrt(d))
        L_tm[i0, i0] = sqrts[0]
        L_tm[i1, i0] = l10 * sqrts[0]
        L_tm[i1, i1] = sqrts[1]
        L_tm[i2, i0] = l20 * sqrts[0]
        L_tm[i2, i1] = l21 * sqrts[1]
        L_tm[i2, i2] = sqrts[2]

        # X = L^{-T} = U_0 * diag(d^{-1/2})
        X_tm[i0, i0] = inv_roots[0]
        X_tm[i0, i1] = (-l10) * inv_roots[1]
        X_tm[i0, i2] = (l10 * l21 - l20) * inv_roots[2]
        X_tm[i1, i1] = inv_roots[1]
        X_tm[i1, i2] = (-l21) * inv_roots[2]
        X_tm[i2, i2] = inv_roots[2]

    # 1x1 pi blocks: B2u (6), B3u (7), B2g (8), B3g (9)
    for idx in (6, 7, 8, 9):
        dp = s_mat[idx, idx].fit(18)
        sq, sh = sqrt_tm(dp)
        ir, ih = inv_root_tm(dp)
        sqrt_hints[idx] = sh
        inv_root_hints[idx] = ih
        L_tm[idx, idx] = sq
        X_tm[idx, idx] = ir

    return L_tm, X_tm, inv_hints, sqrt_hints, inv_root_hints


T8_MODEL = Model.from_row([D, 0, -32 * D, 0, 160 * D, 0, -256 * D, 0, 128 * D])


def compress(p: Model) -> dict:
    row = list(digits(p.c))
    row += [0] * (16 - len(row))
    h = [0] * 8
    for i in reversed(range(8)):
        q = (row[8 + i] + 64) // 128
        h[i] = q
        for j, v in enumerate((1, -32, 160, -256, 128)):
            row[i + 2 * j] -= v * q
    q_m = Model.from_row(h)
    res = (p - Model.from_row(row[:8]) - q_m * T8_MODEL).tighten()
    err = res.radius() + q_m.mass
    return dict(coeff=row[:8], quotient=h, radius_num=err, radius=err / D)


# ---------------------------------------------------------------------------
# Audit against PySCF libcint, w46_real_molecules_benchmark, and Stage 7
# ---------------------------------------------------------------------------
def pyscf_n2(R: float):
    atoms = [('N', (0.0, 0.0, -R / 2)), ('N', (0.0, 0.0, R / 2))]
    basis = {'N': [[int(sh.endswith('p')), *rows] for sh, rows in STO3G_TABLES['N'].items()]}
    mol = gto.M(atom=atoms, unit='Bohr', basis=basis, verbose=0)
    S = mol.intor('int1e_ovlp')
    T = mol.intor('int1e_kin')
    V = mol.intor('int1e_nuc')
    E = mol.intor('int2e')
    return S, T + V, E


def w46_n2_normalized(R: float):
    atoms = [('N', (0.0, 0.0, -R / 2)), ('N', (0.0, 0.0, R / 2))]
    S, H, E, _ = compute_sto3g_integrals(atoms)
    d = 1.0 / np.sqrt(np.diag(S))
    S_n = S * np.outer(d, d)
    H_n = H * np.outer(d, d)
    E_n = np.einsum('i,j,k,l,ijkl->ijkl', d, d, d, d, E, optimize=True)
    return S_n, H_n, E_n


def eval_poly(coeff: list[int], sub_idx: int, R: float) -> float:
    mid, half = float(SUBS[sub_idx][0]), float(SUBS[sub_idx][1])
    x = (R - mid) / half
    val = 0.0
    for c in reversed(coeff):
        val = val * x + c
    return val / D


def run_stage7_rhf_check(S_ao: np.ndarray, H_ao: np.ndarray, E_ao: np.ndarray):
    """Run exact stage7_n2_active_mo.py RHF + active MO extraction at R = 2.068."""
    e = np.eye(10)
    gerade = np.stack([e[0] + e[5], e[1] + e[6], e[4] - e[9]]).T
    ungerade = np.stack([e[0] - e[5], e[1] - e[6], e[4] + e[9]]).T

    def normalized(x):
        return x / math.sqrt(x @ S_ao @ x)

    px, py, dy, dx = map(normalized, (e[2] + e[7], e[3] + e[8], e[3] - e[8], e[2] - e[7]))
    density = np.zeros_like(H_ao)
    for _ in range(600):
        f = H_ao + np.einsum('pqrs,rs->pq', E_ao, density) - 0.5 * np.einsum('prqs,rs->pq', E_ao, density)
        ag, bu = (x @ eigh(x.T @ f @ x, x.T @ S_ao @ x)[1] for x in (gerade, ungerade))
        c = np.column_stack([ag[:, 0], bu[:, 0], ag[:, 1], bu[:, 1],
                             px, py, ag[:, 2], dy, dx, bu[:, 2]])
        new = 2 * c[:, :7] @ c[:, :7].T
        if np.linalg.norm(new - density) < 2e-14:
            break
        density = (density + new) / 2
    else:
        raise ArithmeticError('D2h RHF did not converge')
    for j, sign in ((6, 1), (9, -1)):
        c[:, j] *= sign * np.sign(c[1, j])
    g = np.einsum('pi,qj,pqrs,rk,sl->ijkl', c, c, E_ao, c, c, optimize=True)
    eff = c.T @ H_ao @ c + sum(2 * g[:, :, i, i] - g[:, i, i, :] for i in range(4))
    h_act = eff[4:, 4:].diagonal()
    g_act = g[4:, 4:, 4:, 4:]

    data7 = json.loads((ROOT / 'data/stage7_n2_active_mo.json').read_text())
    h7 = np.array(data7['h_diagonal_num'], dtype=float) / data7['denominator']
    h_diff = float(np.max(np.abs(h_act - h7)))
    g_diff = max(abs(float(g_act[p, q, r, s]) - v / data7['denominator'])
                 for p, q, r, s, v in data7['g_num'])
    from stage7_n2_active_mo import rhf
    h_ref, g_ref, _ = rhf()
    direct_h = float(np.max(np.abs(eff[4:, 4:] - h_ref)))
    direct_g = float(np.max(np.abs(g_act - g_ref)))
    return h_diff, g_diff, direct_h, direct_g


# ---------------------------------------------------------------------------
# Lean hex encoding & certificate emitter
# ---------------------------------------------------------------------------
def enc_row(v: list[int]) -> str:
    assert len(v) == 8 and all(abs(x) < (1 << 79) for x in v)
    return hex(sum((x + (1 << 79)) << (80 * i) for i, x in enumerate(v)))


def render_env(row: dict | None) -> str:
    if row is None:
        return 'zeroEnv'
    return f"unpack {enc_row(row['coeff'])} {enc_row(row['quotient'])}"


def vec_lean(items: list[str], indent: str = '  ') -> str:
    return '![\n' + indent + (',\n' + indent).join(items) + ']'


def emit_anchor_data() -> str:
    modes = (-1, 0, 1, 2, 3, 4)
    coeffs_by_mode = []
    tails_by_mode = []
    for m in modes:
        c_rows = []
        t_rows = []
        for _, a, b in SERIES_GRID:
            terms, tail = integer_terms(m, a, b)
            c_rows.append(str(terms))
            t_rows.append(str(tail))
        coeffs_by_mode.append(vec_lean(c_rows, '    '))
        tails_by_mode.append('![' + ', '.join(t_rows) + ']')
    return (
        'def anchorCoeffs : Fin 6 → Fin 9 → List ℤ := ' + vec_lean(coeffs_by_mode) + '\n\n'
        'def anchorTail : Fin 6 → Fin 9 → ℤ := ' + vec_lean(tails_by_mode)
    )


def emit_invr_data(sub_results: list[dict]) -> str:
    inv_r = [str(sr['inv_r_hint']) for sr in sub_results]
    pows = []
    for sr in sub_results:
        rows = [
            f'⟨{m.n}, {m.c}, {m.mass}, {m.error}, true⟩'
            for m in sr['inv_r_pows']
        ]
        pows.append(vec_lean(rows, '    '))
    return (
        'def invRHints : SubInt → List ℤ := ' + vec_lean(inv_r) + '\n\n'
        'def invRPowTable : SubInt → Fin 5 → TM := ' + vec_lean(pows)
    )


def emit_integrals_data(sub_results: list[dict]) -> str:
    blocks = []

    # overlapEnv, coreEnv, cholLEnv, cholInvTEnv : Sub → AO → AO → PolyEnv
    for key, name in (
        ('S', 'overlapEnv'),
        ('h1', 'coreEnv'),
        ('L', 'cholLEnv'),
        ('X', 'cholInvTEnv'),
    ):
        sub_mats = []
        for sr in sub_results:
            idx = sr[key]
            rows = []
            for i in range(10):
                cols = [render_env(idx.get((i, j))) for j in range(10)]
                rows.append('![' + ', '.join(cols) + ']')
            sub_mats.append(vec_lean(rows, '    '))
        blocks.append(f'def {name} : SubInt → AO → AO → PolyEnv := ' + vec_lean(sub_mats))

    # Cholesky hints: invHints (4 per sub: Ag_d0, Ag_d1, B1u_d0, B1u_d1), sqrtHints (10), invRootHints (10)
    inv_hint_keys = ('Ag_d0', 'Ag_d1', 'B1u_d0', 'B1u_d1')
    inv_h = [vec_lean([str(sr['inv_hints'][k]) for k in inv_hint_keys], '    ') for sr in sub_results]
    blocks.append('def cholInvHints : SubInt → Fin 4 → List ℤ := ' + vec_lean(inv_h))

    sq_h = [vec_lean([str(x) for x in sr['sqrt_hints']], '    ') for sr in sub_results]
    blocks.append('def cholSqrtHints : SubInt → AO → List ℤ := ' + vec_lean(sq_h))

    ir_h = [vec_lean([str(x) for x in sr['inv_root_hints']], '    ') for sr in sub_results]
    blocks.append('def cholInvRootHints : SubInt → AO → List ℤ := ' + vec_lean(ir_h))

    # Precomputed exact IntIntervals for Atom.pairK (81 entries) and K.pi.inv (1 entry),
    # verified once in CCN2Integrals by decide +kernel so Overlap, CoreH & ERI skip all shellNorm/prim work.
    pk_s = []
    for s in range(3):
        pk_t = []
        for t in range(3):
            pk_i = []
            for i in range(3):
                pk_j = []
                for j in range(3):
                    b = pair_k_box(s, t, i, j)
                    pk_j.append(f'⟨{b.lo}, {b.hi}⟩')
                pk_i.append('![' + ', '.join(pk_j) + ']')
            pk_t.append('![' + ', '.join(pk_i) + ']')
        pk_s.append('![' + ', '.join(pk_t) + ']')
    blocks.append('def pairKBox : Shell → Shell → Prim → Prim → I := ' + vec_lean(pk_s))
    blocks.append(f'def piInvBox : I := ⟨{INV_PI.lo}, {INV_PI.hi}⟩')

    return '\n\n'.join(blocks)


def emit_eri_data(reps: list, sub_results: list[dict]) -> str:
    blocks = []

    def quad(r):
        (a, b), (c, d) = r
        return f'(({a},{b}),({c},{d}))'

    blocks.append('def aoRep : Fin 199 → Quartet := ' + vec_lean([quad(r) for r in reps]))

    sub_envs = []
    for sr in sub_results:
        sub_envs.append(vec_lean([render_env(sr['AO_ERI'][i]) for i in range(199)], '    '))
    blocks.append('def aoEriEnv : SubInt → Fin 199 → PolyEnv := ' + vec_lean(sub_envs))

    # Packed lookup table for all 10^4 quartets: 9 bits per entry:
    #   0 = identically zero
    #   1..199 = +aoRep[v-1]
    #   257..455 = -aoRep[v-257]  (bit 8 = sign bit!)
    rep_to_idx = {r: i for i, r in enumerate(reps)}
    packed_lut = 0
    for a in range(10):
        for b in range(10):
            for c in range(10):
                for d in range(10):
                    r, sgn = canon_ao(a, b, c, d)
                    if r is not None:
                        code = (rep_to_idx[r] + 1) + (256 if sgn < 0 else 0)
                        k = ((a * 10 + b) * 10 + c) * 10 + d
                        packed_lut |= code << (9 * k)
    blocks.append('def aoLut : ℕ := ' + hex(packed_lut))
    return '\n\n'.join(blocks)


def inject_block(path: Path, body: str, tag: str = 'MODEL DATA'):
    text = path.read_text()
    head, rest = text.split(f'-- BEGIN {tag}\n')
    _, tail = rest.split(f'-- END {tag}\n')
    path.write_text(head + f'-- BEGIN {tag}\n' + body + f'\n-- END {tag}\n' + tail)


# Check both charts together. Entries with the same radial exponents share
# primitive factors, while high angular orders need smaller kernel batches.
TWO_CENTER_BATCHES = [
    [
        [66, 67, 68, 69],
        [109, 110, 113, 115],
        [190, 193, 194],
        [28, 29, 31, 34, 35, 45, 47],
        [151, 152, 154, 156, 157, 159],
        [7, 8, 10, 13, 14],
        [64],
    ],
    [
        [198],
        [119, 120, 121, 122],
        [23, 54, 24, 25, 43, 55, 56],
        [147, 172, 174],
        [131, 132, 133, 134, 140, 141],
        [75, 76, 78, 80],
    ],
    [
        [189, 162, 169, 170],
        [153, 155, 158, 164, 166],
        [38, 39, 40, 41, 51, 52],
        [94, 95, 96, 97, 106, 107],
        [179, 182, 186],
        [85, 91, 102, 116],
        [118],
    ],
    [
        [168, 187, 188, 191, 192],
        [138, 139, 143, 144, 145, 146],
        [83, 84, 88, 90, 99, 101],
        [15, 16, 17, 18, 19, 20, 21],
        [124, 125, 127, 129, 130, 136, 137],
        [27, 33, 46, 58, 62],
    ],
    [
        [104, 105, 111, 112, 114, 117],
        [160, 161, 163, 165, 167],
        [148, 149, 150, 177, 178],
        [86, 87, 89, 92, 93, 100, 103],
        [2, 3, 4, 6, 12],
        [36, 37, 50, 65],
    ],
    [
        [48, 49, 59, 60, 61, 63],
        [176, 181, 184, 185],
        [70, 71, 72, 73, 74, 77, 79],
        [196],
        [197],
        [81, 82, 98, 108],
    ],
]


def emit_shard(number: int, batches: list[list[int]]) -> str:
    names = [f'b{i}' for i in range(1, len(batches) + 1)]
    rows = [
        'import Conjectures.CoupledCluster.CCN2ERIData',
        '',
        'set_option Elab.async false',
        'set_option maxHeartbeats 30000000',
        '',
        f'namespace W4_CoupledCluster.CCN2ERI{number}',
        '',
        'open CCN2Integrals (SubInt)',
        'open CCN2ERIData.FastERI (aoEriCheck checkBoth checkBoth_sound)',
        '',
        '-- Generated from radial groups by stage9_n2_first_principles.py.',
    ]
    for name, batch in zip(names, batches):
        rows.append(f'def {name} : List (Fin 199) := {batch}')
    rows += ['', 'def idxs : List (Fin 199) := ' + ' ++ '.join(names), '']
    for name in names:
        rows.append(f'private theorem {name}_ok : checkBoth {name} = true := by decide +kernel')
    rows += [
        '',
        'theorem shard_ok (s : SubInt) {idx : Fin 199} (hmem : idx ∈ idxs) :',
        '    aoEriCheck s idx = true := by',
        '  refine checkBoth_sound ?_ s hmem',
        '  simp only [idxs, checkBoth, List.all_append, Bool.and_eq_true_iff]',
        '  exact ' + reduce(
            lambda a, b: f'⟨{a}, {b}⟩', [f'{name}_ok' for name in names]),
        '',
        f'end W4_CoupledCluster.CCN2ERI{number}',
    ]
    return '\n'.join(rows) + '\n'


def main():
    reps, one_c, two_c = build_ao_reps()
    rep_to_idx = {r: i for i, r in enumerate(reps)}

    # Check SAO counts
    sao_pairs = [(i, j) for i in range(10) for j in range(i, 10) if IRREP[i] == IRREP[j]]
    sao_pairs_mod_xy = [p for p in sao_pairs if p <= tuple(sorted((swap_xy_sao(p[0]), swap_xy_sao(p[1]))))]
    sao_quads = [
        (i, j, k, l)
        for i in range(10) for j in range(i, 10)
        for k in range(i, 10) for l in range(k if k > i else j, 10)
        if (IRREP[i] ^ IRREP[j]) == (IRREP[k] ^ IRREP[l])
    ]
    sao_quads_mod_xy = [
        q for q in sao_quads
        if sort4(*q) <= sort4(*(swap_xy_sao(x) for x in q))
    ]
    assert len(sao_pairs) == 16 and len(sao_pairs_mod_xy) == 14
    assert len(sao_quads) == 292 and len(sao_quads_mod_xy) == 211

    sub_results = []
    summary_subs = []

    for sub_idx in range(2):
        eng = SubEngine(sub_idx)
        s_tm: dict[tuple[int, int], Model] = {}
        h_tm: dict[tuple[int, int], Model] = {}
        for i in range(10):
            for j in range(i, 10):
                if IRREP[i] == IRREP[j]:
                    sv, hv = eng.sao_1e(i, j)
                    s_tm[i, j] = s_tm[j, i] = sv
                    h_tm[i, j] = h_tm[j, i] = hv

        L_tm, X_tm, inv_hints, sqrt_hints, inv_root_hints = cholesky_sao(s_tm)

        s_env = {k: compress(v) for k, v in s_tm.items()}
        h_env = {k: compress(v) for k, v in h_tm.items()}
        L_env = {k: compress(v) for k, v in L_tm.items()}
        X_env = {k: compress(v) for k, v in X_tm.items()}

        ao_eri_env = []
        for idx, ((a, b), (c, d)) in enumerate(reps):
            tm = eng.two_ao(a, b, c, d)
            ao_eri_env.append(compress(tm))

        # Check all bounds!
        worst_S = max(r['radius'] for r in s_env.values())
        worst_h1 = max(r['radius'] for r in h_env.values())
        worst_L = max(r['radius'] for r in L_env.values())
        worst_X = max(r['radius'] for r in X_env.values())
        worst_AO = max(r['radius'] for r in ao_eri_env)

        assert max(r['radius_num'] for r in s_env.values()) * 10**9 <= 2 * D
        assert max(r['radius_num'] for r in h_env.values()) * 10**9 <= 2 * D
        assert max(r['radius_num'] for r in L_env.values()) * 10**9 <= 2 * D
        assert max(r['radius_num'] for r in X_env.values()) * 10**9 <= 2 * D
        assert max(r['radius_num'] for r in ao_eri_env) * 10**10 <= D

        # Assemble worst SAO ERI error by 16-term triangle inequality
        worst_SAO_ERI = 0.0
        for i, j, k, l in sao_quads:
            err_sum = 0
            for a, _ in ((SAO_DEF[i][0], 1), (SAO_DEF[i][1], SAO_DEF[i][2])):
                for b, _ in ((SAO_DEF[j][0], 1), (SAO_DEF[j][1], SAO_DEF[j][2])):
                    for c, _ in ((SAO_DEF[k][0], 1), (SAO_DEF[k][1], SAO_DEF[k][2])):
                        for d, _ in ((SAO_DEF[l][0], 1), (SAO_DEF[l][1], SAO_DEF[l][2])):
                            r, _ = canon_ao(a, b, c, d)
                            if r is not None:
                                err_sum += ao_eri_env[rep_to_idx[r]]['radius_num']
            worst_SAO_ERI = max(worst_SAO_ERI, err_sum / D)
        assert worst_SAO_ERI <= 2e-9

        print(
            f'Sub {sub_idx} [{float(SUBS[sub_idx][0]-SUBS[sub_idx][1]):.3f}, '
            f'{float(SUBS[sub_idx][0]+SUBS[sub_idx][1]):.3f}]: '
            f'S={worst_S:.3e}, h1={worst_h1:.3e}, L={worst_L:.3e}, X={worst_X:.3e}, '
            f'AO_ERI={worst_AO:.3e}, SAO_ERI={worst_SAO_ERI:.3e}',
            flush=True,
        )
        sub_results.append(dict(
            inv_r_hint=eng.inv_r_hint,
            inv_r_pows=[eng.invR_pows[2 * k + 1] for k in range(5)],
            S=s_env, h1=h_env, L=L_env, X=X_env,
            inv_hints=inv_hints, sqrt_hints=sqrt_hints, inv_root_hints=inv_root_hints,
            AO_ERI=ao_eri_env,
        ))
        summary_subs.append(dict(
            sub=sub_idx,
            closed_interval=list(SUB_CLOSED[sub_idx]),
            center_millibohr=int(SUBS[sub_idx][0] * 1000),
            half_millibohr=int(SUBS[sub_idx][1] * 1000),
            worst_S=worst_S,
            worst_h1=worst_h1,
            worst_L=worst_L,
            worst_X=worst_X,
            worst_AO_ERI=worst_AO,
            worst_SAO_ERI_assembled=worst_SAO_ERI,
        ))

    # Numerical audits against PySCF, shell-normalized w46, and Stage 7 at R=2.068
    audits = []
    for R in AUDIT_GRID:
        S_p, H_p, E_p = pyscf_n2(R)
        S_w, H_w, E_w = w46_n2_normalized(R)
        w46_diffs = dict(
            S=float(np.max(np.abs(S_p - S_w))),
            h1=float(np.max(np.abs(H_p - H_w))),
            ERI=float(np.max(np.abs(E_p - E_w))),
        )
        assert max(w46_diffs.values()) < 1e-13, (R, w46_diffs)

        S_sao_ref = A_MAT.T @ S_p @ A_MAT
        H_sao_ref = A_MAT.T @ H_p @ A_MAT
        E_sao_ref = np.einsum('ia,jb,kc,ld,ijkl->abcd', A_MAT, A_MAT, A_MAT, A_MAT, E_p, optimize=True)
        L_ref = np.zeros((10, 10))
        X_ref = np.zeros((10, 10))
        for blk in ([0, 1, 2], [3, 4, 5], [6], [7], [8], [9]):
            Lb = np.linalg.cholesky(S_sao_ref[np.ix_(blk, blk)])
            L_ref[np.ix_(blk, blk)] = Lb
            X_ref[np.ix_(blk, blk)] = np.linalg.inv(Lb.T)

        sub_checks = {}
        for sub_idx, (lo, hi) in enumerate(SUB_CLOSED):
            if lo <= R <= hi:
                sr = sub_results[sub_idx]
                err_S = max(abs(eval_poly(sr['S'][i, j]['coeff'], sub_idx, R) - S_sao_ref[i, j])
                            for i, j in sr['S'])
                err_h1 = max(abs(eval_poly(sr['h1'][i, j]['coeff'], sub_idx, R) - H_sao_ref[i, j])
                             for i, j in sr['h1'])
                err_L = max(abs(eval_poly(sr['L'][i, j]['coeff'], sub_idx, R) - L_ref[i, j])
                            for i, j in sr['L'])
                err_X = max(abs(eval_poly(sr['X'][i, j]['coeff'], sub_idx, R) - X_ref[i, j])
                            for i, j in sr['X'])
                err_AO = max(
                    abs(eval_poly(sr['AO_ERI'][idx]['coeff'], sub_idx, R) - E_p[a, b, c, d])
                    for idx, ((a, b), (c, d)) in enumerate(reps)
                )
                # Evaluate assembled SAO ERI polynomial
                err_SAO = 0.0
                for i, j, k, l in sao_quads:
                    val = 0.0
                    for a, ca in ((SAO_DEF[i][0], 1), (SAO_DEF[i][1], SAO_DEF[i][2])):
                        for b, cb in ((SAO_DEF[j][0], 1), (SAO_DEF[j][1], SAO_DEF[j][2])):
                            for c, cc in ((SAO_DEF[k][0], 1), (SAO_DEF[k][1], SAO_DEF[k][2])):
                                for d, cd in ((SAO_DEF[l][0], 1), (SAO_DEF[l][1], SAO_DEF[l][2])):
                                    r, sgn = canon_ao(a, b, c, d)
                                    if r is not None:
                                        val += ca * cb * cc * cd * sgn * eval_poly(
                                            sr['AO_ERI'][rep_to_idx[r]]['coeff'], sub_idx, R
                                        )
                    err_SAO = max(err_SAO, abs(val - E_sao_ref[i, j, k, l]))
                assert max(err_S, err_h1, err_L, err_X, err_SAO) <= 2e-9
                assert err_AO <= 1e-10
                sub_checks[f'sub{sub_idx}'] = dict(
                    S=err_S, h1=err_h1, L=err_L, X=err_X, AO_ERI=err_AO, SAO_ERI=err_SAO
                )
        entry = dict(R=R, pyscf_vs_w46_norm=w46_diffs, envelope_errors=sub_checks)
        if abs(R - 2.068) < 1e-12:
            h_diff, g_diff, direct_h, direct_g = run_stage7_rhf_check(S_p, H_p, E_p)
            assert max(h_diff, g_diff, direct_h, direct_g) < 1e-11
            entry['stage7_2068_mo_diff'] = dict(h_diag=h_diff, g_active=g_diff)
            entry['stage7_2068_direct_diff'] = dict(h_active=direct_h, g_active=direct_g)
            print(f'R=2.068 Stage 7 RHF full tensors: h={direct_h:.3e}, g={direct_g:.3e}')
            print(f'R=2.068 Stage 7 active MO diff: h={h_diff:.3e}, g={g_diff:.3e}')
        audits.append(entry)

    # Sharding plan for the 175 2-center AO ERIs across 6 shards
    shards = [list(it.chain.from_iterable(group)) for group in TWO_CENTER_BATCHES]
    assert len(shards) == 6 and sorted(it.chain.from_iterable(shards)) == two_c

    out = dict(
        pyscf=pyscf.__version__,
        basis_N=TABLE,
        sao_order=list(SAO_NAMES),
        sao_irreps=list(IRREP),
        denominator=D,
        counts=dict(
            sao_overlap_nonzero=len(sao_pairs),
            sao_overlap_unique_mod_xy=len(sao_pairs_mod_xy),
            sao_core_nonzero=len(sao_pairs),
            sao_core_unique_mod_xy=len(sao_pairs_mod_xy),
            ao_eri_unique=len(reps),
            ao_eri_1center=len(one_c),
            ao_eri_2center=len(two_c),
            sao_eri_nonzero=len(sao_quads),
            sao_eri_unique_mod_xy=len(sao_quads_mod_xy),
        ),
        one_center_indices=one_c,
        two_center_shards=shards,
        subintervals=summary_subs,
        audits=audits,
    )
    out_path = ROOT / 'data/stage9_n2_integrals.json'
    out_path.write_text(json.dumps(out, indent=2) + '\n')
    print(f'Wrote {out_path.name} ({len(reps)} AO ERIs: {len(one_c)} 1c + {len(two_c)} 2c across {len(shards)} shards)')

    if '--emit-lean' in sys.argv or '--emit-integrals' in sys.argv:
        inject_block(ROOT / 'CCN2ERIData.lean', emit_anchor_data(), 'ANCHOR DATA')
        inject_block(ROOT / 'CCN2ERIData.lean', emit_invr_data(sub_results), 'INVR DATA')
        inject_block(ROOT / 'CCN2ERIData.lean', emit_integrals_data(sub_results), 'MODEL DATA')
        print('Injected ANCHOR DATA, INVR DATA, and MODEL DATA into CCN2ERIData.lean')
    if '--emit-lean' in sys.argv or '--emit-eri' in sys.argv:
        inject_block(ROOT / 'CCN2ERIData.lean', emit_eri_data(reps, sub_results), 'ERI DATA')
        for number, group in enumerate(TWO_CENTER_BATCHES, 1):
            (ROOT / f'CCN2ERI{number}.lean').write_text(emit_shard(number, group))
        print('Injected ERI DATA into CCN2ERIData.lean and emitted CCN2ERI1 through CCN2ERI6')


if __name__ == '__main__':
    main()
