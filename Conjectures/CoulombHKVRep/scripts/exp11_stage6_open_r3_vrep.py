#!/usr/bin/env python3
"""Stage 6. Radial discretizations and open-space Gaussian Galerkin Full CI.

All binding and spectral-gap certificates in C refer to the projected models.
Analytic integrals remove quadrature error, not basis truncation or roundoff.
"""
from decimal import Decimal, localcontext
import json
from itertools import combinations
import math
from math import pi
from pathlib import Path
from resource import RUSAGE_SELF, getrusage
from time import perf_counter

import numpy as np
from numpy.linalg import norm
from scipy.linalg import eigh, eigh_tridiagonal, solve_banded
from scipy.optimize import brentq
from scipy.special import erf
from scipy.spatial.distance import cdist

START = perf_counter()


def primitive_integrals(centers, z, wells=None, depth=0., mu=1.):
    """Normalized products g_a g_b = S_ab (p/pi)^1.5 exp(-p |x-P|^2)."""
    z = np.broadcast_to(z, len(centers))
    p = z[:, None] + z
    k = z[:, None]*z/p
    s = (2*np.sqrt(z[:, None]*z)/p)**1.5
    d2 = cdist(centers, centers, 'sqeuclidean')
    s *= np.exp(-k*d2)
    weighted = z[:, None]*centers
    mid = ((weighted[:, None]+weighted)/p[:, :, None]).reshape(-1, 3)
    h = k*(3-2*k*d2)*s
    p = p.ravel()
    if wells is not None:
        a = p/(p+mu)
        v = np.exp(-mu*a[:, None]*cdist(mid, wells, 'sqeuclidean')).sum(axis=1)
        h -= depth*s*(a**1.5*v).reshape(s.shape)
    b = p[:, None]*p/(p[:, None]+p)
    x = b*cdist(mid, mid, 'sqeuclidean')
    weight = np.outer(s, s)
    contact = weight*(b/pi)**1.5*np.exp(-x)
    y = np.sqrt(x)
    boys = np.divide(np.sqrt(pi)*erf(y), 2*y, out=np.ones_like(y), where=y != 0)
    eri = weight*2*np.sqrt(b/pi)*boys
    assert np.allclose(np.diag(eri).reshape(s.shape).diagonal(), 2*np.sqrt(z/pi))
    return s, h, eri, contact


def inverse_root(s):
    e, u = eigh(s)
    assert e[0] > 1e-9
    return (u/np.sqrt(e)) @ u.T


def transform(eri, contact, c):
    pair = np.kron(c, c)
    return (pair.T @ eri @ pair).reshape((c.shape[1],)*4), pair.T @ contact @ pair


def octahedron(depth, mu, length, exponents):
    wells = length*np.vstack([np.eye(3), -np.eye(3)])
    centers = np.tile(wells, (len(exponents), 1))
    z = np.repeat(exponents, 6)
    s, h, eri, contact = primitive_integrals(centers, z, wells, depth, mu)
    # Exact reflection parity blocks. Odd x, y, z sectors share the radial basis.
    c = []
    labels = []
    for label in [0, 1, 2, 4]:
        block = np.vstack((np.eye(3), (1 if label == 0 else -1)*np.eye(3)))/np.sqrt(2)
        if label:
            block = block[:, [label.bit_length()-1]]
        p = np.kron(np.eye(len(exponents)), block)
        _, vec = eigh(p.T @ h @ p, p.T @ s @ p)
        c.extend((p @ vec).T)
        labels.extend([label]*len(vec))
    c = np.array(c).T
    idx = np.argsort(np.diag(c.T @ h @ c))
    c, labels = c[:, idx], np.array(labels)[idx]
    e = np.diag(c.T @ h @ c)
    assert norm(c.T @ s @ c-np.eye(len(c))) < 1e-13
    assert norm(c.T @ h @ c-np.diag(e)) < 1e-12
    assert labels[0] == 0 and set(labels[1:4]) == {1, 2, 4}
    assert np.ptp(e[1:4]) < 1e-12 and e[0] < e[1] < e[4]
    perm = np.arange(len(c)).reshape(-1, 3)[:, [1, 0, 2]].ravel()
    swap = c.T @ s @ c[perm]
    return e, labels, *transform(eri, contact, c), c, z, swap


def moves(m, n):
    occ = list(combinations(range(m), n))
    indices = {o:i for i, o in enumerate(occ)}
    op = np.zeros((len(occ), len(occ), m, m))
    for j, o in enumerate(occ):
        for k, q in enumerate(o):
            rest = o[:k]+o[k+1:]
            for p in range(m):
                if p not in rest:
                    new = tuple(sorted((*rest, p)))
                    op[indices[new], j, p, q] = (-1)**(k+new.index(p))
    return np.array(occ, dtype=int), op


class CI:
    """All determinants at minimal |Sz| (or spinless), up to two per spin."""
    def __init__(self, e, labels, eri, up, down):
        self.m = m = len(e)
        self.a, self.ma = moves(m, up)
        self.b, self.mb = moves(m, down)
        self.shape = (len(self.a), len(self.b))
        self.blocks = []
        def same(o):
            if o.shape[1] < 2:
                return np.zeros((len(o), len(o)))
            i, j = o.T
            return eri[i[:, None], i, j[:, None], j] - eri[i[:, None], j, j[:, None], i]

        aa, bb = same(self.a), same(self.b)
        # Gather only nonzero one-electron moves within each parity block.
        left = self.ma.reshape(-1, m*m) @ eri.reshape(m*m, m*m)
        right = self.mb.reshape(-1, m*m)
        ea, eb = e[self.a].sum(1), e[self.b].sum(1)
        parity = np.bitwise_xor.reduce(labels[self.a], 1)[:, None] ^ np.bitwise_xor.reduce(labels[self.b], 1)
        for key in np.unique(parity):
            i, j = np.where(parity == key)
            diag = ea[i]+eb[j]
            interaction = aa[i[:, None], i]*(j[:, None] == j) + bb[j[:, None], j]*(i[:, None] == i)
            if down:
                la = (i[:, None]*len(ea)+i).ravel()
                lb = (j[:, None]*len(eb)+j).ravel()
                nz = np.flatnonzero(np.any(right, axis=1)[lb] & np.any(self.ma.reshape(-1, m*m), 1)[la])
                interaction.ravel()[nz] += np.einsum('ij,ij->i', left[la[nz]], right[lb[nz]])
            assert np.max(abs(interaction-interaction.T)) < 1e-12
            if up != down:
                self.blocks.append((key, i, j, diag, interaction, 0, None))
                continue
            # Spin exchange separates the nearly degenerate triplet and singlet.
            for sign in [1, -1]:
                k = np.where((i < j) | ((i == j) & (sign == 1)))[0]
                if not len(k):
                    continue
                mirror = np.searchsorted(i*len(eb)+j, j[k]*len(eb)+i[k])
                scale = np.where(i[k] == j[k], 2., np.sqrt(2))
                sub = interaction[np.ix_(k,k)] + sign*interaction[np.ix_(k,mirror)]
                self.blocks.append((key, i[k], j[k], diag[k], 2*sub/np.outer(scale,scale), sign, scale))
        assert sum(len(b[1]) for b in self.blocks) == np.prod(self.shape)

    def solve(self, coupling, count):
        levels = []
        for key, i, j, diag, interaction, sign, scale in self.blocks:
            h = coupling*interaction
            h.flat[::len(h)+1] += diag
            _, vectors = eigh(h, subset_by_index=(0, min(count, len(i))-1))
            for x in vectors.T:
                y = h @ x
                energy = x @ y
                residual = norm(y-energy*x)
                assert residual < 1e-10
                state = np.zeros(self.shape)
                if sign:
                    state[i,j] = x/scale
                    state[j,i] += sign*x/scale
                else:
                    state[i,j] = x
                levels.append((energy, state, int(key), sign, residual))
        return sorted(levels, key=lambda item:item[0])

    def density(self, states):
        # Result indexed by bra, ket, orbital pair.
        out = 0
        for x, op in [(states, self.ma), (states.swapaxes(0, 1), self.mb)]:
            pairs = np.einsum('abi,cbj->ijac', x.conj(), x, optimize=True)
            out = out + pairs.reshape(*pairs.shape[:2], -1) @ op.reshape(len(op)**2, -1)
        n = self.a.shape[1]+self.b.shape[1]
        assert np.max(abs(out[..., ::self.m+1].sum(-1)-n*np.eye(states.shape[-1]))) < 1e-11
        return out

    def spin(self, states, spectrum=False):
        up, down = self.a.shape[1], self.b.shape[1]
        raised = list(combinations(range(self.m), up+1))
        reduced = list(combinations(range(self.m), down-1))
        work = np.zeros((len(raised), len(reduced), states.shape[-1]))
        for i, a in enumerate(self.a):
            for j, b in enumerate(self.b):
                for k, q in enumerate(b):
                    if q not in a:
                        new = tuple(sorted((*a, q)))
                        rest = tuple(np.delete(b, k))
                        work[raised.index(new), reduced.index(rest)] += (-1)**(new.index(q)+k)*states[i,j]
        sz = (up-down)/2
        raised_states = work.reshape(-1, states.shape[-1])
        s2 = raised_states.T @ raised_states+sz*(sz+1)*np.eye(states.shape[-1])
        return np.linalg.eigvalsh(s2) if spectrum else np.diag(s2)


def traceless(d):
    mats = []
    for i in range(1, d):
        x = np.zeros(d)
        x[:i], x[i] = 1., -i
        mats.append(np.diag(x)/norm(x))
    for i,j in combinations(range(d),2):
        x = np.zeros((d,d))
        x[i,j] = x[j,i] = 1/np.sqrt(2)
        mats.append(x)
    return np.array(mats)


def gram_matrix(ci, states, contact):
    d = states.shape[-1]
    basis = traceless(d)
    density = ci.density(states)
    columns = basis.reshape(len(basis), -1) @ density.reshape(d*d, -1)
    gram = columns @ contact @ columns.T
    return basis, density, gram


def icosahedron(radius):
    from scipy.spatial.transform import Rotation
    group = Rotation.create_group("I")
    rot = group.as_matrix()
    # 30 directed twofold axes. Their stabilizer fixes diagonal quadrupoles.
    _, keep = np.unique(np.round(rot[:,:,2], 12), axis=0, return_index=True)
    rot = rot[keep]
    assert len(rot) == 30
    axes = group.as_rotvec()[np.isclose(group.magnitude(), 2*pi/5)]
    axes = axes[axes[np.arange(len(axes)), np.argmax(abs(axes), axis=1)] > 0]
    axes /= norm(axes, axis=1)[:,None]
    frame = traceless(3)
    shell = np.einsum("ia,jab,ib->ij", axes, frame, axes)*np.sqrt(1.5)
    c = np.einsum('iab,jab->ij', rot @ frame[0] @ rot.transpose(0,2,1), frame)
    centers = np.vstack((radius*rot[:,:,2], np.zeros(3)))
    s, _, eri, contact = primitive_integrals(centers, 1.)
    return shell, c, s, eri, contact, centers


def k6_orbitals(data):
    _, c, s, eri, contact, _ = data
    x = np.column_stack((np.zeros(30), c))
    x = np.vstack((x, np.r_[1., np.zeros(5)]))
    x = x @ inverse_root(x.T@s@x)
    return x, *transform(eri, contact, x)


def align_k6(levels):
    # Polar factor of the overlap with the noninteracting doublets
    # |0 up, j up, 0 down>, j=1,...,5, fixes the degenerate CI frame.
    states = np.stack([v[1] for v in levels[:5]], axis=-1)
    u, sigma, vt = np.linalg.svd(states[:5,0])
    assert min(sigma) > .9
    return states @ (u@vt).T


class Radial:
    """Mass-lumped linear elements, zero endpoints, x_i=sqrt(dr_i) u_i."""
    def __init__(self, radius=1600., n=4095):
        nodes = np.sinh(np.linspace(0., np.arcsinh(radius), n+2))
        h = np.diff(nodes)
        dr = .5*(h[:-1]+h[1:])
        self.r = nodes[1:-1]
        self.w = 4*pi*self.r**2*dr
        self.diag = .5*(1/h[:-1]+1/h[1:])/dr
        self.off = -.5/h[1:-1]/np.sqrt(dr[1:]*dr[:-1])
        self.h = h
        self.dr = dr
        self._dec_cache = None

    def _ensure_decimal(self):
        if self._dec_cache is None:
            with localcontext() as ctx:
                ctx.prec = 80
                diag_dec = [Decimal.from_float(float(a)) for a in self.diag]
                off_dec = [Decimal.from_float(float(a)) for a in self.off]
                off2_dec = [a * a for a in off_dec]
                w_dec = [Decimal.from_float(float(a)) for a in self.w]
                self._dec_cache = (diag_dec, off_dec, off2_dec, w_dec)
        return self._dec_cache

    def energy(self, x):
        return .5*np.sum(np.diff(np.r_[0., x/np.sqrt(self.dr), 0.])**2/self.h)

    def ground(self, v):
        e, vec = eigh_tridiagonal(self.diag+v, self.off, select='i', select_range=(0,0), tol=1e-15)
        return float(e[0]), abs(vec[:,0])

    def neg_inertia(self, v):
        """IEEE-754 float64 Sturm / LDL^T negative-eigenvalue count (fast screen;
        subject to double-precision pivot roundoff near zero eigenvalues; use
        neg_inertia_decimal for near-threshold verification)."""
        d = self.diag + v
        off2 = self.off * self.off
        neg = 0
        piv = float(d[0])
        prev_zero = (piv == 0.)
        reset_next = False
        if piv < 0.:
            neg += 1
        for i in range(1, len(d)):
            if prev_zero:
                neg += 1
                prev_zero = False
                reset_next = True
                continue
            if reset_next:
                piv = float(d[i])
                reset_next = False
            else:
                piv = float(d[i]) - float(off2[i-1]) / piv
            if piv < 0.:
                neg += 1
            elif piv == 0.:
                prev_zero = True
        return neg

    def neg_inertia_decimal(self, v, prec=70, shift=None):
        """High-precision Decimal Sturm / LDL^T negative-eigenvalue count on the
        exact assembled float64 tridiagonal matrix entries."""
        diag_dec, _, off2_dec, _ = self._ensure_decimal()
        with localcontext() as ctx:
            ctx.prec = prec
            zero = Decimal(0)
            s = zero if shift is None else shift
            if isinstance(v, list):
                d_seq = [diag_dec[i] + v[i] - s for i in range(len(diag_dec))]
            else:
                d_seq = [diag_dec[i] + Decimal.from_float(float(v[i])) - s for i in range(len(diag_dec))]
            neg = 0
            piv = d_seq[0]
            prev_zero = (piv == zero)
            reset_next = False
            if piv < zero:
                neg += 1
            for i in range(1, len(d_seq)):
                if prev_zero:
                    neg += 1
                    prev_zero = False
                    reset_next = True
                    continue
                if reset_next:
                    piv = d_seq[i]
                    reset_next = False
                else:
                    piv = d_seq[i] - off2_dec[i-1] / piv
                if piv < zero:
                    neg += 1
                elif piv == zero:
                    prev_zero = True
            return neg

    @staticmethod
    def _action_dec(x, d_eff, off):
        n = len(x)
        y = [d_eff[i] * x[i] for i in range(n)]
        for i in range(n - 1):
            oi = off[i]
            y[i] += oi * x[i + 1]
            y[i + 1] += oi * x[i]
        return y

    @staticmethod
    def _thomas_dec(d, off, rhs1, rhs2=None):
        n = len(d)
        c = [Decimal(0)] * (n - 1)
        y1 = [Decimal(0)] * n
        b0 = d[0]
        c[0] = off[0] / b0
        y1[0] = rhs1[0] / b0
        if rhs2 is None:
            for i in range(1, n - 1):
                oi_prev = off[i - 1]
                denom = d[i] - oi_prev * c[i - 1]
                c[i] = off[i] / denom
                y1[i] = (rhs1[i] - oi_prev * y1[i - 1]) / denom
            denom = d[n - 1] - off[n - 2] * c[n - 2]
            y1[n - 1] = (rhs1[n - 1] - off[n - 2] * y1[n - 2]) / denom
            for i in range(n - 2, -1, -1):
                y1[i] -= c[i] * y1[i + 1]
            return y1
        y2 = [Decimal(0)] * n
        y2[0] = rhs2[0] / b0
        for i in range(1, n - 1):
            oi_prev = off[i - 1]
            denom = d[i] - oi_prev * c[i - 1]
            c[i] = off[i] / denom
            y1[i] = (rhs1[i] - oi_prev * y1[i - 1]) / denom
            y2[i] = (rhs2[i] - oi_prev * y2[i - 1]) / denom
        denom = d[n - 1] - off[n - 2] * c[n - 2]
        y1[n - 1] = (rhs1[n - 1] - off[n - 2] * y1[n - 2]) / denom
        y2[n - 1] = (rhs2[n - 1] - off[n - 2] * y2[n - 2]) / denom
        for i in range(n - 2, -1, -1):
            ci = c[i]
            y1[i] -= ci * y1[i + 1]
            y2[i] -= ci * y2[i + 1]
        return y1, y2

    def _ground_decimal(self, d_lin, v_init, prec=70):
        """High-precision Decimal ground eigenpair via shifted inverse iteration."""
        _, off, _, _ = self._ensure_decimal()
        with localcontext() as ctx:
            ctx.prec = prec
            v = [Decimal.from_float(float(vi)) for vi in v_init]
            nrm = sum(vi * vi for vi in v).sqrt()
            v = [vi / nrm for vi in v]
            n = len(v)
            tol = Decimal("1e-55")
            for it in range(25):
                av = self._action_dec(v, d_lin, off)
                rq = sum(v[i] * av[i] for i in range(n))
                res = sum((av[i] - rq * v[i]) ** 2 for i in range(n)).sqrt()
                if res < tol:
                    break
                shift = Decimal(0) if (it == 0 and abs(rq) < Decimal("1e-7")) else (rq - max(res, Decimal("1e-58")))
                y = self._thomas_dec([d_lin[i] - shift for i in range(n)], off, v)
                nrm = sum(yi * yi for yi in y).sqrt()
                v = [abs(yi) / nrm for yi in y]
            av = self._action_dec(v, d_lin, off)
            rq = sum(v[i] * av[i] for i in range(n))
            return rq, v

    def _minimize_decimal(self, rho, eps, eta, x0_init, v_vac_init, vac_init, prec=70):
        """High-precision Decimal solver for near-threshold / near-saturation regimes
        on the exact assembled float64 tridiagonal matrix and weights."""
        diag_dec, off, _, w_dec = self._ensure_decimal()
        w = self.w
        tail = -eta * (1 + self.r ** 2) ** (-0.25)
        linear = tail - rho / eps
        n = len(diag_dec)
        with localcontext() as ctx:
            ctx.prec = prec
            zero = Decimal(0)
            one = Decimal(1)
            half = Decimal("0.5")
            three = Decimal(3)
            tol_stop = Decimal("1e-50")
            tol_assert = Decimal("1e-40")
            eps_dec = Decimal.from_float(float(eps))
            d_lin = [diag_dec[i] + Decimal.from_float(float(linear[i])) for i in range(n)]
            inv_weps = [one / (w_dec[i] * eps_dec) for i in range(n)]

            if abs(vac_init) <= 1e-8 or x0_init is None:
                vac_dec, v_vac_dec = self._ground_decimal(d_lin, v_vac_init, prec=prec)
                assert vac_dec < zero, (eps, eta, str(vac_dec))
                vac_f = float(vac_dec)
            else:
                vac_dec = Decimal.from_float(float(vac_init))
                v_vac_dec = None
                vac_f = float(vac_init)

            if x0_init is None:
                denom_q = sum(inv_weps[i] * (v_vac_dec[i] ** 4) for i in range(n))
                amp = ((-vac_dec) / denom_q).sqrt()
                x = [amp * vi for vi in v_vac_dec]
            else:
                x = [Decimal.from_float(float(xi)) for xi in x0_init]

            # Step A: Exact unconstrained zero-multiplier Newton (mu = 0, m > 0)
            for _ in range(40):
                d0 = [inv_weps[i] * x[i] * x[i] for i in range(n)]
                grad = self._action_dec(x, [d_lin[i] + d0[i] for i in range(n)], off)
                res = sum(g * g for g in grad).sqrt()
                x_nrm = sum(xi * xi for xi in x).sqrt()
                if res < tol_stop * max(one, x_nrm):
                    break
                step = self._thomas_dec([d_lin[i] + three * d0[i] for i in range(n)], off, grad)
                t = one
                while t > Decimal("1e-20"):
                    cand = [x[i] - t * step[i] for i in range(n)]
                    if min(cand) >= zero:
                        d_c = [inv_weps[i] * cand[i] * cand[i] for i in range(n)]
                        g_c = self._action_dec(cand, [d_lin[i] + d_c[i] for i in range(n)], off)
                        r_c = sum(g * g for g in g_c).sqrt()
                        if r_c < res or r_c < tol_stop * max(one, x_nrm):
                            x = cand
                            break
                    t *= half
                else:
                    break
            d0 = [inv_weps[i] * x[i] * x[i] for i in range(n)]
            grad = self._action_dec(x, [d_lin[i] + d0[i] for i in range(n)], off)
            res = sum(g * g for g in grad).sqrt()
            m0_dec = sum(xi * xi for xi in x)
            assert res < tol_assert * max(one, m0_dec.sqrt()) and min(x) >= zero, (
                eps, eta, str(res), str(m0_dec))

            if m0_dec <= one:
                x_f = np.array([float(xi) for xi in x], dtype=float)
                res_f = float(norm(self.action(x_f, tail + (x_f * x_f / w - rho) / eps)))
                e0 = self.ground(tail + (x_f * x_f / w - rho) / eps)[0]
                m0_f = float(x_f @ x_f)
                assert (0. < m0_f <= 1.0 + 1e-11 and abs(e0) < 1e-8 and res_f < 1e-11), (
                    eps, eta, e0, res_f, m0_f)
                return x_f, e0, res_f, vac_f, 0.0

            # Step B: Exact mass-saturated bordered Newton (m = 1, mu < 0)
            inv_s = one / m0_dec.sqrt()
            x = [xi * inv_s for xi in x]
            d = [inv_weps[i] * x[i] * x[i] for i in range(n)]
            ax = self._action_dec(x, [d_lin[i] + d[i] for i in range(n)], off)
            E = sum(x[i] * ax[i] for i in range(n))
            for _ in range(40):
                d = [inv_weps[i] * x[i] * x[i] for i in range(n)]
                grad = self._action_dec(x, [d_lin[i] + d[i] - E for i in range(n)], off)
                res = sum(g * g for g in grad).sqrt()
                m_cur = sum(xi * xi for xi in x)
                m_err = abs(m_cur - one)
                if res < tol_stop and m_err < tol_stop:
                    break
                u, z = self._thomas_dec([d_lin[i] + three * d[i] - E for i in range(n)], off, grad, x)
                xz = sum(x[i] * z[i] for i in range(n))
                xu = sum(x[i] * u[i] for i in range(n))
                change = (half * (one - m_cur) + xu) / xz
                dx = [-u[i] + change * z[i] for i in range(n)]
                t = one
                while t > Decimal("1e-20"):
                    cand = [x[i] + t * dx[i] for i in range(n)]
                    if min(cand) >= zero:
                        x = cand
                        E = E + t * change
                        break
                    t *= half
                else:
                    break
            d = [inv_weps[i] * x[i] * x[i] for i in range(n)]
            grad = self._action_dec(x, [d_lin[i] + d[i] - E for i in range(n)], off)
            res = sum(g * g for g in grad).sqrt()
            m_err = abs(sum(xi * xi for xi in x) - one)
            assert res < tol_assert and m_err < tol_assert and E < zero and min(x) >= zero, (
                eps, eta, str(E), str(res), str(m_err))
            x_f = np.array([float(xi) for xi in x], dtype=float)
            mu_f = float(E)
            res_f = float(norm(self.action(x_f, tail + (x_f * x_f / w - rho) / eps - mu_f)))
            e_f = self.ground(tail + (x_f * x_f / w - rho) / eps)[0]
            m1 = float(x_f @ x_f)
            assert (abs(e_f - mu_f) < 1e-8 and mu_f < 0. and res_f < 1e-11
                    and abs(m1 - 1.) < 1e-11 and abs(mu_f * (m1 - 1.)) < 1e-9
                    and x_f.min() >= 0.), (eps, eta, e_f, mu_f, res_f, m1, x_f.min())
            return x_f, mu_f, res_f, vac_f, mu_f

    def action(self, x, v):
        y = (self.diag+v)*x
        y[:-1] += self.off*x[1:]
        y[1:] += self.off*x[:-1]
        return y

    def minimize(self, rho, eps, eta):
        w = self.w
        tail = -eta*(1+self.r**2)**(-.25)
        linear = tail-rho/eps
        vacuum_energy, v_vac = self.ground(linear)
        # Step 1: Sturm inertia check for vacuum branch (m = 0, mu = 0);
        # use 70-digit Decimal whenever the ground eigenvalue is within 1e-8 of 0.
        if abs(vacuum_energy) <= 1e-8:
            if self.neg_inertia_decimal(linear, prec=70) == 0:
                return np.zeros_like(w), max(vacuum_energy, 0.), 0., max(vacuum_energy, 0.), 0.
            return self._minimize_decimal(rho, eps, eta, None, v_vac, vacuum_energy, prec=70)
        if self.neg_inertia(linear) == 0:
            return np.zeros_like(w), max(vacuum_energy, 0.), 0., max(vacuum_energy, 0.), 0.

        def obj(vec):
            return (0.5*self.energy(vec) + 0.5*np.dot(linear, vec*vec)
                    + 0.25/eps*np.sum(vec**4/w))

        # Step 2: Converge the unconstrained zero-multiplier positive branch (mu = 0, m > 0)
        # completely before testing mass saturation m > 1.
        alpha2 = max(-vacuum_energy, 1e-30) / (np.sum(v_vac**4/w)/eps)
        x_vac = np.sqrt(alpha2)*v_vac
        x_tf = np.sqrt(w*eps*np.maximum(-linear, 0.))
        x0 = x_tf if obj(x_tf) < obj(x_vac) else x_vac
        for _ in range(200):
            d0 = x0*x0/(w*eps)
            grad = self.action(x0, linear+d0)
            res0 = float(norm(grad))
            scale0 = max(1.0, float(norm(x0)))
            if res0 < 1e-12*scale0:
                break
            accepted0 = False
            if self.neg_inertia(linear+3*d0) == 0:
                diag0 = self.diag+linear+3*d0
                ab0 = np.array([np.r_[0., self.off], diag0, np.r_[self.off, 0.]])
                step = solve_banded((1,1), ab0, grad)
                f_cur = obj(x0)
                cand1 = x0 - step
                if cand1.min() >= -1e-14:
                    c1 = np.maximum(cand1, 0.)
                    res1 = float(norm(self.action(c1, linear+c1*c1/(w*eps))))
                    if res1 < 0.9*res0 or obj(c1) < f_cur:
                        x0 = c1
                        accepted0 = True
                if not accepted0:
                    t = 0.5
                    while t > 1e-12:
                        cand = x0 - t*step
                        if cand.min() >= 0. and obj(cand) < f_cur:
                            x0 = cand
                            accepted0 = True
                            break
                        t *= 0.5
            if not accepted0:
                e_g, v_g = self.ground(linear+d0)
                if e_g < 0.:
                    s_opt = (-eps*e_g) / float(np.sum(v_g**4/w))
                    x0 = np.sqrt(x0*x0 + s_opt*v_g*v_g)
                else:
                    # Strictly positive definite H(x0); take a small projected Newton step
                    diag0 = self.diag+linear+3*d0
                    ab0 = np.array([np.r_[0., self.off], diag0, np.r_[self.off, 0.]])
                    step = solve_banded((1,1), ab0, grad)
                    f_cur = obj(x0)
                    t = 1.0
                    while t > 1e-12:
                        cand = np.maximum(x0 - t*step, 0.)
                        if obj(cand) < f_cur:
                            x0 = cand
                            break
                        t *= 0.5
                    else:
                        break
        m0 = float(x0 @ x0)
        res0 = float(norm(self.action(x0, tail+(x0*x0/w-rho)/eps)))
        assert res0 < 1e-9*max(1.0, float(norm(x0))) and x0.min() >= 0., (eps, eta, res0, m0, x0.min())
        # Near the mass-saturation boundary m0 ≈ 1, switch to 70-digit Decimal on the
        # exact assembled tridiagonal matrix to prevent float64 ULP sign flips.
        if abs(m0 - 1.0) <= 1e-5:
            return self._minimize_decimal(rho, eps, eta, x0, v_vac, vacuum_energy, prec=70)
        if m0 < 1.0:
            e0 = self.ground(tail+(x0*x0/w-rho)/eps)[0]
            mu = 0.0
            assert (0. < m0 <= 1.0 + 1e-11 and abs(e0) < 1e-8
                    and abs(mu*(m0-1.)) < 1e-12), (eps, eta, e0, res0, m0)
            return x0, e0, res0, vacuum_energy, mu

        # Step 3: Mass-saturated branch (m = 1, mu < 0) via incremental bordered Newton,
        # warm-started from the lowest-energy candidate among normalized x0, v_vac, and sqrt(w*rho),
        # with positivity/SPD guard via convex optimal damping toward the positive ground state.
        x_norm = x0 / np.sqrt(m0)
        x_tar = np.sqrt(w * np.maximum(rho, 0.))
        if norm(x_tar) > 0.:
            x_tar /= norm(x_tar)
            x = min((x_norm, v_vac.copy(), x_tar), key=obj)
        else:
            x = x_norm if obj(x_norm) <= obj(v_vac) else v_vac.copy()
        energy = float(x @ self.action(x, tail+(x*x/w-rho)/eps))
        for _ in range(160):
            d = x*x/(w*eps)
            grad = self.action(x, linear+d-energy)
            residual = float(norm(grad))
            mass_err = abs(float(x @ x) - 1.)
            if residual < 1e-13 and mass_err < 1e-13:
                break
            accepted = False
            if self.neg_inertia(linear+3*d-energy) == 0:
                diag = self.diag+linear+3*d-energy
                ab = np.array([np.r_[0., self.off], diag, np.r_[self.off, 0.]])
                u, z = solve_banded((1,1), ab, np.column_stack((grad, x))).T
                denom = float(x @ z)
                if denom > 0.:
                    change = (.5*(1.-x@x)+x@u)/denom
                    dx = -u + change*z
                    cand1 = x + dx
                    if cand1.min() >= -1e-14 and abs(float(cand1 @ cand1) - 1.) < max(0.05, 0.5*mass_err):
                        res1 = float(norm(self.action(cand1, linear+cand1*cand1/(w*eps)-(energy+change))))
                        if res1 < 0.95*residual or res1 < 1e-13:
                            x = cand1
                            energy = energy + change
                            accepted = True
                    if not accepted:
                        xu = np.maximum(x, 0.)
                        xu /= norm(xu)
                        f_cur = obj(xu)
                        t = 0.5
                        while t >= 1e-6:
                            cand = xu + t*dx
                            if cand.min() >= -1e-14:
                                c_norm = np.maximum(cand, 0.)
                                c_norm /= norm(c_norm)
                                if obj(c_norm) < f_cur:
                                    x = c_norm
                                    energy = float(x @ self.action(x, linear+x*x/(w*eps)))
                                    accepted = True
                                    break
                            t *= 0.5
            if not accepted:
                xu = np.maximum(x, 0.)
                xu /= norm(xu)
                _, v_g = self.ground(linear+xu*xu/(w*eps))
                f_cur = obj(xu)
                s = 1.0
                while s > 1e-12:
                    cand = np.sqrt((1.-s)*xu*xu + s*v_g*v_g)
                    cand /= norm(cand)
                    if obj(cand) < f_cur:
                        x = cand
                        energy = float(x @ self.action(x, linear+x*x/(w*eps)))
                        break
                    s *= 0.5
                else:
                    break
        residual = float(norm(self.action(x, tail+(x*x/w-rho)/eps-energy)))
        e = self.ground(tail+(x*x/w-rho)/eps)[0]
        m1 = float(x @ x)
        mu = float(energy)
        if mu >= -1e-11 or abs(m1 - 1.) >= 1e-11 or residual >= 1e-9:
            return self._minimize_decimal(rho, eps, eta, x0, v_vac, vacuum_energy, prec=70)
        assert (abs(e-energy) < 1e-8 and mu < 0. and residual < 1e-9
                and abs(m1-1.) < 1e-11 and abs(mu*(m1-1.)) < 1e-9 and x.min() >= -1e-14), (
            eps, eta, e, energy, residual, m1, x.min())
        return x, energy, residual, vacuum_energy, mu


def helium(n):
    from scipy.sparse import diags, eye, kronsum
    from scipy.sparse.linalg import splu
    h = 12/(n+1)
    r = np.arange(1,n+1)*h
    v = -2/r
    off = np.full(n-1, -.5/h**2)
    diag = 1/h**2+v
    atom = diags([off, diag, off], [-1,0,1], format='csr')
    e1, u = eigh_tridiagonal(diag, off, select='i', select_range=(0,0))
    e1 = e1[0]
    repulsion = 1/np.maximum.outer(r,r)
    h2 = kronsum(atom, atom, format='csr') + diags(repulsion.ravel())
    # Inverse iteration with a positive resolvent preserves relative tail
    # accuracy. A positive eigenvector is the Jacobi ground state.
    lu = splu((h2+2.95*eye(n*n)).tocsc(), permc_spec="MMD_AT_PLUS_A")
    state = np.outer(u,u).ravel()
    for _ in range(22):
        state = lu.solve(state)
        state /= norm(state)
    e2 = state @ (h2 @ state)
    residual = norm(h2 @ state-e2*state)
    ion = e1-e2
    psi = state.reshape(n,n)
    amplitude = norm(psi,axis=1)
    rho = 2*amplitude**2/(4*pi*r*r*h)
    conditional = psi/amplitude[:,None]
    lps = v-(atom @ amplitude)/amplitude-ion
    # Discrete product rule. Each edge contributes ||chi_j-chi_i||²/4h².
    pauli = np.zeros(n)
    edge = np.sum(np.diff(conditional,axis=0)**2,1)/(4*h*h)
    pauli[:-1] += edge*amplitude[1:]/amplitude[:-1]
    pauli[1:] += edge*amplitude[:-1]/amplitude[1:]
    cond = np.sum(conditional**2*repulsion,1)
    response = np.sum(conditional*(atom @ conditional.T).T,1)-e1
    error = max(abs(lps-v-pauli-cond-response))
    gap = lps-v
    return dict(points=n, h=h, E1=e1, E2=e2, ionization=ion, eigen_residual=residual,
                minimum_LPS_minus_v=gap.min(), r_at_min=r[gap.argmin()],
                minimum_pauli=pauli.min(), minimum_conditional=cond.min(),
                minimum_response=response.min(), max_identity_error=error,
                minimum_wavefunction=state.min(), density_mass=4*pi*h*(r*r)@rho,
                tail_r_times_gap=(r*gap)[-1], r=r, rho=rho, v_LPS=lps,
                pauli=pauli, conditional_interaction=cond, response=response)


def distance(ci, states, contact, coeff, z, gap, directions):
    """Lower bound from rank, upper bound from an explicit complex pure state."""
    d = states.shape[-1]
    rank = d-1
    basis, density, gram = gram_matrix(ci, states, contact)
    eigen = np.linalg.eigvalsh(gram)
    assert min(eigen) > 0
    bound = np.sqrt(eigen[0]/(rank*d))
    target = np.trace(density, axis1=0, axis2=1)/d
    candidates = []
    for idx, x in enumerate(directions):
        # Real and imaginary parts of h complex spin columns give 2h real columns.
        q = np.linalg.qr(x[:,None], mode="complete")[0][:,1:]/np.sqrt(rank)
        # Canonicalize column signs deterministically across BLAS/LAPACK builds.
        for col in range(q.shape[1]):
            nz = np.flatnonzero(abs(q[:,col]) > 1e-10)
            if len(nz) and q[nz[0], col] < 0.:
                q[:,col] = -q[:,col]
        pure = q[:,::2]+1j*q[:,1::2]
        witness = (pure @ pure.conj().T).real
        assert np.linalg.matrix_rank(witness) == rank and abs(np.trace(witness)-1) < 1e-14
        diff = np.einsum("ij,ijp->p", witness, density)-target
        actual = float(np.sqrt(diff @ contact @ diff))
        coords = np.einsum("aij,ij->a", basis, witness)
        eigen_res = float(norm(gram @ coords-eigen[0]*coords))
        candidates.append((actual, idx, witness, pure, eigen_res))
    # Quantized deterministic tie-breaking avoids cross-platform witness drift when distances tie.
    min_act = min(c[0] for c in candidates)
    actual, _, witness, pure, eigen_res = min(
        candidates, key=lambda t: (int(round((t[0] - min_act) / 1e-12)), t[1]))
    assert abs(actual-bound) < 1e-13 and eigen_res < 1e-12, (actual, bound, eigen_res)
    # |rho-rho_*| <= N sum_a |phi_a|², since both densities are nonnegative.
    # Each normalized primitive has known supremum (2 zeta/pi)^(3/4).
    n = ci.a.shape[1]+ci.b.shape[1]
    supremum = n*norm((2*z/pi)**.75 @ abs(coeff))**2
    lower = bound**2/supremum
    levy = gap*lower**2/(4*n*n)
    assert levy > 0
    return dict(spatial_multiplicity_d=d, spin_multiplicity_h=rank//2,
                gram=gram, gram_eigenvalues=eigen, gram_min=eigen[0],
                distance_L2=bound, witness_rank=rank, witness=witness,
                spin_amplitudes_real=pure.real, spin_amplitudes_imag=pure.imag,
                witness_distance_L2=actual, witness_attainment_error=abs(actual-bound),
                witness_gram_eigen_residual=eigen_res, density_difference_Linf_upper=supremum,
                distance_L1_lower=lower, levy_lieb_gap_lower=levy)


def cluster(coupling, levels, count, lower):
    energies = np.array([item[0] for item in levels])
    chain = np.array([*lower, energies[0]])
    gap = energies[count]-energies[0]
    assert np.all(np.diff(np.r_[0.,chain]) < 0)
    assert np.ptp(energies[:count]) < 1e-11 and gap > 1e-8
    return {"lambda":coupling, "E_by_N":chain, "ionization_by_N":-np.diff(np.r_[0.,chain]),
            "cluster_dimension_in_sector":count, "ground_splitting":np.ptp(energies[:count]),
            "spectral_gap":gap, "max_residual":max(v[4] for v in levels[:count+1])}


def exterior_swap(swap, occ):
    i,j = occ.T
    return swap[i[:,None],i]*swap[j[:,None],j]-swap[i[:,None],j]*swap[j[:,None],i]


def paired(ci, states, contact):
    # Sz=0 contains all 3x3 up/down pairs. The six additional states have
    # parallel shell spins, with each unordered orbital pair occurring twice.
    spin = ci.spin(states, spectrum=True)
    assert norm(spin-np.repeat([0.,2.], [6,3])) < 1e-12
    multiplicity = int(np.sum(1+2*np.rint(spin/2)))
    assert multiplicity == 15
    parallel = np.zeros((ci.m,ci.m))
    for a,b in combinations(range(1,4), 2):
        for orbital in [0,0,a,b]:
            parallel[orbital,orbital] += 2
    avg = np.trace(ci.density(states), axis1=0, axis2=1)
    target = (avg+parallel.ravel())/multiplicity
    p = np.zeros((*ci.shape,1))
    for j in range(1,4):
        i = np.where((ci.a == [0,j]).all(1))[0][0]
        p[i,i,0] = 1/np.sqrt(3)
    assert abs(norm(states.reshape(-1,9).T @ p.ravel())-1) < 1e-13
    diff = ci.density(p)[0,0]-target
    residual = np.sqrt(diff @ contact @ diff)
    assert residual < 1e-14
    return dict(ground_irrep="T1u^2", ground_dimension_all_spins=multiplicity,
                S_squared_spectrum_Sz0=spin,
                paired_purification_residual_L2=residual, distance_L2=0.)


def second_order(ci):
    # The shell pair is simple within each xy-parity / spin-exchange block.
    # Use the full sum over virtual determinants, without fitting CI energies.
    coeffs = {}
    for key, _, _, diagonal, interaction, sign, _ in ci.blocks:
        if key != 3:
            continue
        k = diagonal.argmin()
        higher = np.arange(len(diagonal)) != k
        denominators = diagonal[higher]-diagonal[k]
        assert min(denominators) > 0
        coeffs["T2g" if sign == 1 else "T1g"] = np.array([
            diagonal[k], interaction[k,k], -np.sum(interaction[k,higher]**2/denominators)])
    diff = coeffs["T1g"]-coeffs["T2g"]
    assert abs(diff[0]) < 1e-12 and diff[1] < 0 < diff[2]
    coeffs["T1g_minus_T2g"] = diff
    return coeffs


def c_octahedron():
    params = dict(depth=10., mu=1., length=1.3, exponents=[.65,2.])
    e, labels, eri, contact, coeff, z, swap = octahedron(**params)
    pair = CI(e,labels,eri,1,1)
    triple = CI(e,labels,eri,2,1)
    four = CI(e,labels,eri,2,2)
    two = CI(e,labels,eri,2,0)
    assert np.prod(four.shape) == 4356
    mirror = exterior_swap(swap, four.a)
    dirs = (np.ones(3), np.eye(3)[0])
    rows = []
    for coupling in [0.,.05,.1,.11305,.12,.15,.25,.5,1.]:
        lower = [e[0], pair.solve(coupling,1)[0][0], triple.solve(coupling,1)[0][0]]
        levels = four.solve(coupling, 10 if not coupling else 4)
        count = 3 if coupling else 9
        row = cluster(coupling, levels, count, lower)
        states = np.stack([v[1] for v in levels[:count]],axis=-1)
        if not coupling:
            row.update(paired(four,states,contact))
        else:
            # Check both partners explicitly. Odd in x,y and even in z
            # distinguishes xy (T2g) and the axial z component (T1g) by swap.
            for k, sign in [(0, levels[0][3]), (3, -levels[0][3])]:
                partners = levels[k:k+3]
                assert {a[2] for a in partners} == {3,5,6}
                assert all(a[3] == sign for a in partners)
                assert np.ptp([a[0] for a in partners]) < 1e-11
                xy = next(a[1] for a in partners if a[2] == 3)
                character = np.sum(xy*(mirror @ xy @ mirror.T))
                spin = four.spin(np.stack([a[1] for a in partners],axis=-1))
                assert abs(character-sign) < 1e-11
                if sign == 1:
                    assert max(spin) < 1e-20
                else:
                    assert max(abs(spin-2)) < 1e-11
                name = "T2g" if sign == 1 else "T1g"
                row[name] = dict(energy=partners[0][0], S_squared=spin, swap_xy=character)
                if k == 0:
                    row["ground_irrep"] = name
                    row["ground_dimension_all_spins"] = 3 if sign == 1 else 9
            row["E_T1g_minus_E_T2g"] = row["T1g"]["energy"]-row["T2g"]["energy"]
            if row["ground_irrep"] == "T2g":
                row.update(distance(four,states,contact,coeff,z,row["spectral_gap"],dirs))
            else:
                row.update(spatial_multiplicity_d=3, spin_multiplicity_h=3, distance_L2=0.)
        rows.append(row)
    assert [r["ground_irrep"] for r in rows[1:]] == ["T1g"]*2+["T2g"]*6
    def splitting(lam):
        levels = four.solve(lam,1)
        return (next(v[0] for v in levels if v[2:4] == (3,-1))
                -next(v[0] for v in levels if v[2:4] == (3,1)))
    crossing = brentq(splitting, .1, .11305, xtol=1e-11)
    assert abs(splitting(crossing)) < 1e-11
    # Directly evaluate the T2g right-limit distance at lambda = lambda_c.
    cross_levels = four.solve(crossing, 4)
    t2g_at_cross = [v for v in cross_levels if v[2] in {3,5,6} and v[3] == 1][:3]
    assert len(t2g_at_cross) == 3 and np.ptp([v[0] for v in t2g_at_cross]) < 1e-11
    t2g_cross_states = np.stack([v[1] for v in t2g_at_cross], axis=-1)
    t2g_cross_dist = distance(four, t2g_cross_states, contact, coeff, z, 1., dirs)["distance_L2"]
    first_post_row = next(r for r in rows if abs(r["lambda"] - .11305) < 1e-12)
    spinless = []
    for coupling in [0.,.5,1.]:
        levels = two.solve(coupling,4)
        row = cluster(coupling,levels,3,[e[0]])
        assert {a[2] for a in levels[:3]} == {1,2,4}
        vz = next(a[1] for a in levels[:3] if a[2] == 4)
        character = np.sum(vz*(mirror @ vz))
        assert abs(character-1) < 1e-12
        states = np.stack([a[1] for a in levels[:3]],axis=-1)
        row.update(ground_irrep="T1u",swap_xy=character)
        row.update(distance(two,states,contact,coeff,z,row["spectral_gap"],dirs))
        spinless.append(row)
    return dict(parameters=params, orbital_energies=e, determinants_Sz0=4356,
                energy_coefficients_orders_0_to_2=second_order(four),
                C1_N4_q2=rows, T1g_T2g_crossing_lambda=crossing,
                crossing_note="At lambda = lambda_c, T1g (S=1) and T2g (S=0) are simultaneously degenerate; distance jumps at lambda -> lambda_c+.",
                crossing_T2g_right_limit_distance_L2=t2g_cross_dist,
                first_post_crossing_sample_lambda=.11305,
                first_post_crossing_sample_distance_L2=first_post_row["distance_L2"],
                C2_N2_q1=spinless)


def c_k6():
    # Six orthonormal site orbitals obtained by rotating a scalar plus a real
    # icosahedral 5-dimensional shell. This protects degeneracy under Coulomb.
    data = icosahedron(4.5)
    x, eri, contact = k6_orbitals(data)
    sites = np.column_stack([np.ones(6)/np.sqrt(6), np.sqrt(5/6)*data[0]])
    h = -2*np.eye(6)-np.ones((6,6))
    e = np.diag(sites.T @ h @ sites)
    assert norm(sites.T @ sites-np.eye(6)) < 1e-13
    assert norm(sites.T @ h @ sites-np.diag([-8.,-2.,-2.,-2.,-2.,-2.])) < 1e-13
    assert norm(x.T @ data[2] @ x-np.eye(6)) < 1e-13
    labels = np.zeros(6, dtype=int)
    pair = CI(e,labels,eri,1,1)
    triple = CI(e,labels,eri,2,1)
    rows = []
    for coupling in [0., .1, .5, 1.]:
        levels = triple.solve(coupling,6)
        row = cluster(coupling,levels,5,[e[0],pair.solve(coupling,1)[0][0]])
        states = align_k6(levels)
        spin = triple.spin(states)
        assert max(abs(spin-.75)) < 1e-12
        row.update(S_squared=spin, ground_dimension_all_spins=10)
        row.update(distance(triple,states,contact,x,np.ones(len(x)),row["spectral_gap"],data[0]))
        rows.append(row)
    return dict(site_hamiltonian=h, site_to_shell=sites, orbital_energies=e,
                model_note="6-orbital tight-binding one-body Hamiltonian h = -2 I_6 - 1 1^T paired with exact whole-space Gaussian/Boys two-electron integrals (distinct from a direct PDE discretization of the 15-channel K6 domain); levy_lieb_gap_lower is evaluated in IEEE-754 double precision (not interval arithmetic).",
                orbital_construction="central s + 5 quadrupolar combinations on 30 icosahedral edge axes",
                radius=4.5, zeta=1., centers=data[-1], primitive_to_site_coefficients=x @ sites.T,
                C3_N3_q2=rows)


def part_a():
    from scipy.special import beta, betainc
    radius = 1600.
    grid = Radial(radius)
    epsilons = [.5,.1,.02,.005,.001,1e-4,1e-5]
    critical = 2/(3*pi**2)
    rho_alg_grid = 1/pi**2/(1+grid.r**2)**2
    # 70-digit Decimal Sturm inertia ULP bisection guarantees minimize() and evaluate()
    # agree down to 1 float64 ULP around grid_critical.
    lo_c, hi_c = .06, .07
    assert (grid.neg_inertia_decimal(-rho_alg_grid/lo_c, prec=70) > 0
            and grid.neg_inertia_decimal(-rho_alg_grid/hi_c, prec=70) == 0)
    while math.nextafter(lo_c, hi_c) < hi_c:
        mid_c = 0.5*(lo_c + hi_c)
        if mid_c <= lo_c or mid_c >= hi_c:
            break
        if grid.neg_inertia_decimal(-rho_alg_grid/mid_c, prec=70) > 0:
            lo_c = mid_c
        else:
            hi_c = mid_c
    grid_critical = hi_c
    assert (grid.neg_inertia_decimal(-rho_alg_grid/math.nextafter(grid_critical, 0.), prec=70) > 0
            and grid.neg_inertia_decimal(-rho_alg_grid/grid_critical, prec=70) == 0
            and grid.neg_inertia_decimal(-rho_alg_grid/math.nextafter(grid_critical, 1.), prec=70) == 0)
    # At threshold u=r/sqrt(1+r²) is a positive zero-energy resonance on R^3;
    # on the finite Dirichlet box [0, R], the lowest eigenvalue shifts slightly
    # upward, giving grid_critical < critical = 2/(3 pi^2).
    def evaluate(mesh, name, eps, eta, cutoff, thresh=None):
        r = mesh.r
        if name == "algebraic":
            rho, f = 1/pi**2/(1+r**2)**2, .25
        else:
            rho, f = np.exp(-r*r)/pi**1.5, .75
        x, e, residual, vac, mu = mesh.minimize(rho,eps,eta)
        mass = float(x@x)
        diff = abs(x*x/mesh.w-rho)
        row = dict(epsilon=eps, eta=eta, mass=mass, mu=mu, E1=e,
                   vacuum_linearization=vac, residual=residual,
                   F1=mesh.energy(x), target_F1=f, F1_error=abs(mesh.energy(x)-f))
        for p in [1,2,3]:
            # Extend the trial density by zero and integrate the untruncated
            # algebraic target outside the grid using the incomplete beta.
            a = 2*p-1.5
            tail = (2*pi**(1-2*p)*beta(a,1.5)*betainc(a,1.5,1/(1+cutoff**2))
                    if name == "algebraic" else 0.)
            row[f"L{p}_error"] = (mesh.w @ diff**p+tail)**(1/p)
        # Universal KKT complementarity assertions: m in [0,1], mu <= 0, mu*(m-1)=0.
        assert -1e-12 <= mass <= 1.0 + 1e-11 and mu <= 1e-11 and abs(mu*(mass-1.)) < 1e-9
        crit_use = grid_critical if thresh is None else thresh
        if eta > 0:
            assert abs(mass-1) < 1e-11 and e < 0 and mu < 0
        elif eps >= crit_use:
            assert vac >= 0 and mass == 0. and mu == 0.
        else:
            assert vac < 0 and 0. < mass <= 1.0 + 1e-11
        return row

    unpenalized = [evaluate(grid,"algebraic",eps,0.,radius)
                   for eps in [.001,.01,.1,1.,5.,20.,100.]]
    threshold_box_probe = evaluate(grid,"algebraic",.0675,0.,radius)
    assert threshold_box_probe["mass"] == 0. and threshold_box_probe["vacuum_linearization"] > 0.
    grid_threshold_self_check = evaluate(grid,"algebraic",grid_critical,0.,radius)
    assert grid_threshold_self_check["mass"] == 0. and grid_threshold_self_check["mu"] == 0.
    vacuum_ulp_probes = [
        evaluate(grid, "algebraic", ep, 0., radius)
        for ep in [math.nextafter(grid_critical, 0.), grid_critical, math.nextafter(grid_critical, 1.)]
    ]
    assert vacuum_ulp_probes[0]["vacuum_linearization"] < 0. and 0. < vacuum_ulp_probes[0]["mass"] < 1. and vacuum_ulp_probes[0]["mu"] == 0.
    assert vacuum_ulp_probes[1]["vacuum_linearization"] >= 0. and vacuum_ulp_probes[1]["mass"] == 0. and vacuum_ulp_probes[1]["mu"] == 0.
    assert vacuum_ulp_probes[2]["vacuum_linearization"] >= 0. and vacuum_ulp_probes[2]["mass"] == 0. and vacuum_ulp_probes[2]["mu"] == 0.
    partial_occupancy_probes = [evaluate(grid,"algebraic",eps,0.,radius)
                                for eps in [.06747, .0673, .067076, .067075, .06706, .067]]
    assert all(r["residual"] < 1e-11 for r in partial_occupancy_probes)
    assert all(0. < r["mass"] < 1. and r["mu"] == 0. for r in partial_occupancy_probes[:4])
    assert all(abs(r["mass"] - 1.) < 1e-11 and r["mu"] < 0. for r in partial_occupancy_probes[4:])
    # 70-digit Decimal ULP bisection of the mass-saturation boundary m0 = 1
    lo_s, hi_s = 0.067074, 0.067075
    while math.nextafter(lo_s, hi_s) < hi_s:
        mid_s = 0.5*(lo_s + hi_s)
        if mid_s <= lo_s or mid_s >= hi_s:
            break
        if grid.minimize(rho_alg_grid, mid_s, 0.)[4] < 0.:
            lo_s = mid_s
        else:
            hi_s = mid_s
    grid_saturation = hi_s
    algebraic_saturation_probes = [
        evaluate(grid, "algebraic", ep, 0., radius)
        for ep in [0.06707424104526, 0.06707424104526638, 0.06707424104527336, 0.0670742410452734]
    ]
    assert all(r["residual"] < 1e-11 for r in algebraic_saturation_probes)
    saturation_ulp_probes = [
        evaluate(grid, "algebraic", ep, 0., radius)
        for ep in [math.nextafter(grid_saturation, 0.), grid_saturation, math.nextafter(grid_saturation, 1.)]
    ]
    assert all(r["residual"] < 1e-11 for r in saturation_ulp_probes)
    assert abs(saturation_ulp_probes[0]["mass"] - 1.) < 1e-11 and saturation_ulp_probes[0]["mu"] < 0.
    assert 0. < saturation_ulp_probes[1]["mass"] <= 1.0 + 1e-11 and saturation_ulp_probes[1]["mu"] == 0.
    assert 0. < saturation_ulp_probes[2]["mass"] <= 1.0 + 1e-11 and saturation_ulp_probes[2]["mu"] == 0.
    assert sum(row["mass"] == 0. for row in unpenalized) == 5
    sequence = {}
    keys = ["L1_error","L2_error","L3_error","F1_error"]
    for name in ["algebraic","gaussian"]:
        rows = [evaluate(grid,name,eps,.2*eps,radius) for eps in epsilons]
        increases = {}
        for key in keys:
            delta = np.diff([v[key] for v in rows])
            increases[key] = [[epsilons[i],epsilons[i+1]] for i in np.where(delta >= 0)[0]]
            assert np.all(delta[1:] < 0)
            assert (delta[0] > 0 if name == "algebraic" else delta[0] < 0)
        sequence[name] = dict(rows=rows, monotone_decrease=not any(increases.values()),
                              nondecreasing_steps=increases)
    # Check the unexpected increase independently at half the resolution
    # with the outer radius reduced by a factor of two.
    coarse = Radial(800.,2047)
    check = [evaluate(coarse,"algebraic",eps,.2*eps,800.) for eps in epsilons[:2]]
    for key in keys:
        assert check[0][key] < check[1][key]
        assert max(abs(check[i][key]-sequence["algebraic"]["rows"][i][key])
                   for i in range(2)) < 1e-4

    r,w = grid.r,grid.w
    v = np.zeros_like(r)
    v[r<2] = -.92*np.exp(1-1/(1-(r[r<2]/2)**2))
    e_star, x_star = grid.ground(v)
    assert e_star < 0
    target = x_star**2/w
    paths = {}
    for name in ["vanishing_eta","fixed_eta"]:
        rows = []
        for eps in epsilons+[1e-6,1e-7]:
            eta = .2*eps if name == "vanishing_eta" else .05
            x,e,res,_,_ = grid.minimize(target,eps,eta)
            u = (x*x/w-target)/eps
            rows.append(dict(epsilon=eps, eta=eta, mass=x@x, E1=e, residual=res,
                             u_L2=np.sqrt(w @ u**2), u_minus_v_L2=np.sqrt(w @ (u-v)**2)))
        paths[name] = rows
    assert np.all(np.diff([v["u_minus_v_L2"] for v in paths["vanishing_eta"]]) < 0)
    assert np.all(np.diff([v["u_L2"] for v in paths["fixed_eta"]]) > 0)
    return dict(radius=radius, points=len(r), grid="sinh, Dirichlet endpoints",
                critical_epsilon=critical, continuum_critical_epsilon=critical,
                grid_critical_epsilon=grid_critical,
                grid_saturation_epsilon=grid_saturation,
                grid_threshold_self_check=grid_threshold_self_check,
                vacuum_ulp_probes=vacuum_ulp_probes,
                threshold_box_probe=threshold_box_probe,
                partial_occupancy_probes=partial_occupancy_probes,
                algebraic_saturation_probes=algebraic_saturation_probes,
                saturation_ulp_probes=saturation_ulp_probes,
                unpenalized=unpenalized, alpha=.5,
                penalized=sequence, algebraic_coarse_radius=800., algebraic_coarse_check=check,
                well="-.92 exp(1-1/(1-r²/4)) on r<2, zero outside", E_star=e_star,
                v_star_L2=np.sqrt(w @ v**2), potential_paths=paths)


def part_b():
    fine = helium(479)
    coarse = helium(239)
    for row in [fine,coarse]:
        assert row["minimum_wavefunction"] > 0 and row["eigen_residual"] < 1e-10
        assert row["ionization"] > 0 and abs(row["density_mass"]-2) < 1e-12
        assert row["minimum_LPS_minus_v"] > 0 and row["max_identity_error"] < 1e-10
        assert min(row["minimum_pauli"],row["minimum_conditional"],row["minimum_response"]) >= 0
        r = row["r"]
        diff = row["v_LPS"]+2/r
        assert np.all(np.diff(diff[r>6]) < 0) and abs(row["tail_r_times_gap"]-1) < 1e-6
    # 1/2 (ell'' + ell'^2 + 2 ell'/r), ell = log sqrt(rho)
    r = np.array([.1,1.,2.,5.,10.,50.,100.,1e3,1e5])
    def bohm(first, second):
        return .5*(second+first**2+2*first/r)
    alg = (r*r-3)/(1+r*r)**2
    gauss = .5*(r*r-3)
    hydrogen = .5-1/r
    assert np.allclose(alg,bohm(-2*r/(1+r*r),2*(r*r-1)/(1+r*r)**2),atol=1e-14)
    assert np.allclose(gauss,bohm(-r,-1)) and np.allclose(hydrogen,bohm(-1.,0.))
    deficit = np.maximum(fine["ionization"]-alg,0.)
    assert abs(deficit[-1]-fine["ionization"]) < 1e-9 and gauss[-1] > 1e9
    assert np.allclose((hydrogen-.5)*r,-1.)
    return dict(radial_s_wave=dict(R_max=12., Z=2, N=2, q=2, coupling=1.,
                coarse={k:v for k,v in coarse.items() if np.ndim(v)==0}, fine=fine,
                ionization_Richardson=(4*fine["ionization"]-coarse["ionization"])/3),
                corridor=dict(r=r, algebraic=alg, gaussian=gauss, hydrogen=hydrogen,
                    formulas=["(r^2-3)/(1+r^2)^2","(r^2-3)/2","1/2-1/r"],
                    lower_deficit=deficit, lower_limit_for_any_positive_I="I",
                    upper_gaussian_limit="+infinity", hydrogen_I=.5))


def main():
    if not __debug__:
        raise RuntimeError("This experiment requires assertions enabled.")
    result = {"experiment": "exp11_stage6_open_r3_vrep",
              "A_MY":part_a(), "B_LPS":part_b(),
              "C_Galerkin":dict(scope="Whole-space integrals, finite-basis binding and gap bounds",
                                octahedron=c_octahedron(), K6=c_k6())}
    result.update(wall_seconds=perf_counter()-START, peak_RSS_KiB=getrusage(RUSAGE_SELF).ru_maxrss)
    path = Path(__file__).resolve().parents[1]/"logs"/(Path(__file__).stem+".json")
    payload = json.dumps(result, indent=2, ensure_ascii=False, allow_nan=False,
                         default=lambda obj: obj.tolist())
    path.write_text(payload+"\n",encoding="utf-8")
    parsed = json.loads(path.read_text(encoding="utf-8"))
    assert parsed == json.loads(payload)
    print("A algebraic nondecreasing steps",parsed["A_MY"]["penalized"]["algebraic"]["nondecreasing_steps"])
    print("B min(v_LPS-v)",parsed["B_LPS"]["radial_s_wave"]["fine"]["minimum_LPS_minus_v"])
    print("C crossing",parsed["C_Galerkin"]["octahedron"]["T1g_T2g_crossing_lambda"])
    print(f"JSON verified, {perf_counter()-START:.3f} s, {getrusage(RUSAGE_SELF).ru_maxrss} KiB")


if __name__ == "__main__":
    main()
