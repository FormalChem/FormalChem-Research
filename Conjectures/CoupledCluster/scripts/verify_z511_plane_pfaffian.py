"""Exact F_10007 plane certificate. All polynomial coefficient indices ascend.

The grid recovers the numerator and denominator separately, even where the
denominator vanishes. SymPy checks exact division in F_p[x,y]. The Sylvester
determinant has x-degree at most 24*23 by the total-degree bound on g.
"""
from __future__ import annotations

import json
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path

import numpy as np
import sympy as sp

from verify_z511_pfaffian_f10007 import (
    P, build_B_mod_p, build_K_mod_p, build_LU_mod_p, det_mod_p,
    pfaffian_mod_p, z410_eval_mod_p,
)

SEED = 511
PAIRS = list(combinations_with_replacement(range(3), 2))
OUTPUT = Path(__file__).resolve().parents[1] / "data/stage6_z511_plane_pfaffian.json"


def right_inverse(matrix):
    """Leftmost pivots, original row order. Return a section supported on pivots."""
    m, n = matrix.shape
    identity = np.eye(m, dtype=np.int64)
    a = np.hstack((matrix, identity))
    pivots = []
    for j in range(n):
        i = len(pivots)
        nz = np.flatnonzero(a[i:, j])
        if not len(nz):
            continue
        k = i + nz[0]
        a[[i, k]] = a[[k, i]]
        a[i] = a[i] * pow(int(a[i, j]), -1, P) % P
        factors = a[:, j].copy()
        factors[i] = 0
        a = (a - factors[:, None] * a[i]) % P
        pivots.append(j)
        if len(pivots) == m:
            break
    assert len(pivots) == m
    result = np.zeros((n, m), dtype=np.int64)
    result[pivots] = a[:, n:]
    assert np.array_equal(matrix @ result % P, identity)
    assert np.array_equal(matrix[:, pivots] @ result[pivots] % P, identity)
    return pivots, result


def plane():
    rng = np.random.default_rng(SEED)
    u = rng.integers(1, P, size=(3, 45), dtype=np.int64)
    maps = np.array([build_LU_mod_p(row.tolist()) for row in u], dtype=np.int64)
    pol = np.zeros((6, 15, 3, 45), dtype=np.int64)
    for r, (i, j) in enumerate(PAIRS):
        pol[r, :, j] = maps[i]
        pol[r, :, i] = maps[j]
    pol = pol.reshape(90, 135)
    pivots, right = right_inverse(pol)
    free = sorted(set(range(135)) - set(pivots))
    v = np.zeros(135, dtype=np.int64)
    v[free] = rng.integers(1, P, size=len(free), dtype=np.int64)
    v = (v - right @ (pol @ v % P)) % P
    assert not (pol @ v % P).any()
    # (01,02,03,12,13,23) in the fiber matrix, (23,13,12) in V.
    coords = np.hstack((u, v.reshape(3, 3, 15)[:, ::-1, :].reshape(3, 45)))
    equations = []
    base = [np.array(z410_eval_mod_p(row.tolist())) for row in coords]
    for i, j in PAIRS:
        value = base[i] if i == j else (
            z410_eval_mod_p((coords[i] + coords[j]).tolist()) - base[i] - base[j]) % P
        equations.append(value.tolist())
    assert np.array_equal(np.array(equations).ravel(), pol @ v % P)
    minor = pol[:, pivots]
    det = det_mod_p(minor.tolist())
    assert det
    return coords, dict(U=u.tolist(), V=v.reshape(3, 45).tolist(), X=coords.tolist(),
                        polarized_equations=equations, M_pol=pol.tolist(),
                        pivot_columns=pivots, free_columns=free, pivot_minor=minor.tolist(),
                        pivot_det=det, pivot_inverse=right[pivots].tolist(), R_inv=right.tolist())


def fiber_and_blocks(coords):
    b = np.array([build_B_mod_p(row.tolist()) for row in coords], dtype=np.int64)
    k = np.array([build_K_mod_p(row.tolist()) for row in coords], dtype=np.int64)
    assert not ((b + b.transpose(0, 2, 1)) % P).any()
    for i, j in PAIRS:
        assert not ((b[i] @ k[j] + b[j] @ k[i]) % P).any()

    z, x, y = sp.symbols("z x y")
    coeffs = []
    for pi in range(15):
        blocks = k[:, pi::15, :]
        h = sum((s * sp.Matrix(a.tolist()) for s, a in zip((z, x, y), blocks)),
                sp.zeros(4)).applyfunc(lambda f: sp.Poly(f, z, x, y, modulus=P).as_expr())
        assert h == -h.T
        pf = sp.Poly(h[0, 1]*h[2, 3] - h[0, 2]*h[1, 3] + h[0, 3]*h[1, 2],
                     z, x, y, modulus=P)
        assert sp.Poly(h.det(method="domain-ge"), z, x, y, modulus=P) == pf**2
        coeffs.append([int(pf.coeff_monomial(m)) % P for m in (z*z, x*z, y*z, x*x, x*y, y*y)])
    c = np.array(coeffs[:6], dtype=np.int64)
    _, inv = right_inverse(c)
    det = det_mod_p(c.tolist())
    assert det
    return b, k, dict(block_coefficients=coeffs, C_pf=c.tolist(), C_pf_inv=inv.tolist(),
                      C_pf_det=det, verified_skew_determinants=15)


def interpolate(values):
    """Consecutive nodes 0,...,n-1. Newton differences, then monomial basis."""
    n = len(values)
    a = values.copy()
    for d in range(1, n):
        a[d:] = (a[d:] - a[d-1:-1]) * pow(d, -1, P) % P
    for d in range(n - 2, -1, -1):
        a[d:-1] = (a[d:-1] - d * a[d+1:]) % P
    return a


def reduced(b, k):
    drop = [0, 15, 30, 45]
    keep = [j for j in range(60) if j not in drop]
    b = b[:, keep, :][:, :, keep]
    k = k[:, drop, :]
    grid = np.empty((29, 29, 2), dtype=np.int64)
    for i in range(29):
        for j in range(29):
            sub = (b[0] + i * b[1] + j * b[2]) % P
            ker = (k[0] + i * k[1] + j * k[2]) % P
            grid[i, j] = pfaffian_mod_p(sub.tolist()), det_mod_p(ker.tolist())
    table = interpolate(interpolate(grid).swapaxes(0, 1)).swapaxes(0, 1)
    x, y = sp.symbols("x y")
    numer, denom = [sp.Poly.from_dict(
        {(i, j): int(t[i, j]) for i, j in zip(*np.nonzero(t))}, (x, y), modulus=P)
        for t in table.transpose(2, 0, 1)]
    assert numer.total_degree() == 28 and denom.total_degree() == 4
    g = numer.exquo(denom)
    assert g.total_degree() == 24 and numer == denom * g
    for i in range(29):
        for j in range(29):
            pf, det = map(int, grid[i, j])
            assert int(denom.eval({x: i, y: j})) % P == det
            assert int(g.eval({x: i, y: j})) * det % P == pf

    def dense(f):
        d = int(f.total_degree())
        return [[int(f.nth(i, j)) % P for j in range(d + 1)] for i in range(d + 1)]

    return g, dict(drop=drop, grid_nodes=list(range(29)), Pf_56=dense(numer),
                   det_K_drop=dense(denom), g=dense(g), degree=24)


def resultant(g, coeffs):
    x, y = g.gens
    samples = []
    checks = {}
    for i in range(553):
        # Ascending y-coefficients, Horner in x.
        f = np.zeros(25, dtype=np.int64)
        for row in reversed(coeffs):
            f = (i * f + row) % P
        assert f[-1]
        df = (np.arange(1, 25) * f[1:]) % P
        syl = np.zeros((47, 47), dtype=np.int64)
        for j in range(23):
            syl[j, j:j+25] = f[::-1]
        for j in range(24):
            syl[j+23, j:j+24] = df[::-1]
        samples.append(det_mod_p(syl.tolist()))
    r = interpolate(np.array(samples, dtype=np.int64))
    assert r[-1]
    poly = sp.Poly.from_list(r[::-1].tolist(), gens=x, modulus=P)
    for i in (0, 1, 17, 511, 552, 553, 2026, P-1):
        f = g.eval(x, i)
        expected = int(f.resultant(f.diff(y))) % P
        assert int(poly.eval(i)) % P == expected
        checks[i] = expected
    return poly, checks


def bezout(poly, names):
    a, b, d = poly.gcdex(poly.diff())
    assert d.is_one and (a * poly + b * poly.diff()).is_one

    def coeffs(f):
        return [int(c) % P for c in reversed(f.all_coeffs())]

    return dict(zip(names, map(coeffs, (poly, a, b))), degree=int(poly.degree()),
                leading_coefficient=int(poly.LC()) % P)


def discrepancy():
    coeff = sum(comb(75, 70-j) * 2**(70-j) * (-3)**j * comb(j+4, 4) for j in range(71))
    c55 = sum(comb(a+3, 3) * (-1)**a * sum((-1)**b * 2**(55-a-b) for b in range(56-a))
              for a in range(56))
    diff = coeff - 2**15 * c55
    assert coeff == 155468855403116289558 and diff == 5204205078
    return dict(coefficient_H70=coeff, c55_at_1=c55, scaled_c55=2**15*c55, difference=diff)


def main():
    coords, plane_data = plane()
    b, k, pf = fiber_and_blocks(coords)
    g, reduced_data = reduced(b, k)
    t = sp.Symbol("t")
    leading = sp.Poly.from_list([int(g.nth(24-j, j)) for j in reversed(range(25))],
                                gens=t, modulus=P)
    assert leading.degree() == 24
    infinity = bezout(leading, ("g24", "u", "v"))
    r, samples = resultant(g, reduced_data["g"])
    discriminant = bezout(r, ("R", "a", "b"))
    discriminant["sympy_samples"] = samples
    data = dict(modulus=P, seed=SEED, monomials=["z^2", "xz", "yz", "x^2", "xy", "y^2"],
                coefficient_order="ascending, bivariate [x exponent][y exponent]",
                plane=plane_data, pfaffians=pf, reduced=reduced_data,
                infinity=infinity, resultant=discriminant, virtual_bundle=discrepancy())
    OUTPUT.write_text(json.dumps(data, separators=(",", ":")) + "\n", encoding="utf-8")
    print(f"90 equations; pivot det={plane_data['pivot_det']}; C_pf det={pf['C_pf_det']}")
    print(f"deg g=24; leading g24={infinity['leading_coefficient']}; "
          f"deg R={r.degree()}; leading R={discriminant['leading_coefficient']}; both gcds=1")
    print(data["virtual_bundle"])
    print(f"Saved {OUTPUT}")


if __name__ == "__main__":
    main()
