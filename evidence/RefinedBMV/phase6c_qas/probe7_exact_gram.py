"""Phase 6C probe 7 -- EXACT rational Gram certificates for the block
(2-step averaged trace-SOS) where it exists, and the exact boundary statement.

The block-SOS asks for Hermitian PSD matrices G^{(a,b)} (a,b in [d]) with

    sum_{(a,b)} sum_{j,l} G^{(a,b)}_{jl} B_aj B_jb  conj(B_al B_lb)  ==  Delta_{n,4}

as an identity of quartics.  The coefficient matching is a *rational* linear
system A x = b (x = the real parameters of all blocks), so any solution can be
written down exactly: we parametrise the affine solution set over Q, pick a
rational point inside the PSD region, and then

  * verify  A x = b  with exact rational arithmetic (zero tolerance), and
  * verify every block Gram is positive definite by an exact rational LDL^T.

That upgrades "the solver found a feasible point" to a machine-checkable
certificate, one per (d, spectrum, n).

Run:  PYTHONDONTWRITEBYTECODE=1 python3 -B probe7_exact_gram.py
"""
import itertools
import json
import os
import sys
from fractions import Fraction

import numpy as np
import sympy as sp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common6c as c6

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "out")
os.makedirs(OUT, exist_ok=True)
CB = __import__("math").comb


def real_symbols(d):
    return list(sp.symbols(f"p0:{d*d}", real=True))


def herm_symbolic(d, p):
    B = sp.zeros(d, d)
    k = 0
    for i in range(d):
        B[i, i] = p[k]
        k += 1
    for i in range(d):
        for j in range(i + 1, d):
            B[i, j] = p[k] + sp.I * p[k + 1]
            B[j, i] = p[k] - sp.I * p[k + 1]
            k += 2
    return B


def build(d, spectrum, n):
    """Return (positions, A rows as dicts over var index, b, layouts)."""
    p = real_symbols(d)
    B = herm_symbolic(d, p)
    # quartic of Delta
    expr = sp.Integer(0)
    for i, j, k, l in itertools.product(range(d), repeat=4):
        M = c6.slack_exact([Fraction(spectrum[i]), Fraction(spectrum[j]),
                            Fraction(spectrum[k]), Fraction(spectrum[l])], n)
        if M == 0:
            continue
        expr += sp.Rational(M.numerator, M.denominator) * B[i, j] * B[j, k] * B[k, l] * B[l, i]
    poly = sp.Poly(sp.expand(expr), *p)
    quartic = {}
    for exps, coef in zip(poly.monoms(), poly.coeffs()):
        c = sp.Rational(coef)
        quartic[tuple(exps)] = Fraction(int(c.p), int(c.q))
    alpha_keys = sorted(quartic.keys())
    apos = {k: i for i, k in enumerate(alpha_keys)}

    # block monomials
    blocks = {}
    for a in range(d):
        for b in range(d):
            blocks[(a, b)] = [sp.expand(B[a, j] * B[j, b]) for j in range(d)]

    layouts = {}
    off = 0
    for key in blocks:
        xp = [(i, j) for i in range(d) for j in range(i, d)]
        yp = [(i, j) for i in range(d) for j in range(i + 1, d)]
        layouts[key] = (off, xp, yp)
        off += len(xp) + len(yp)
    nvar = off

    rows = []
    for ai, alpha in enumerate(alpha_keys):
        coeff = {}
        for key, ms in blocks.items():
            for j in range(d):
                for l in range(d):
                    e = sp.expand(ms[j] * sp.conjugate(ms[l]))
                    pj = sp.Poly(e, *p)
                    v = 0 + 0j
                    for exps, cf in zip(pj.monoms(), pj.coeffs()):
                        if exps == alpha:
                            v += complex(cf)
                    if v == 0:
                        continue
                    off_k, xp, yp = layouts[key]
                    xi = {pq: off_k + t for t, pq in enumerate(xp)}
                    yi = {pq: off_k + len(xp) + t for t, pq in enumerate(yp)}
                    jl = (min(j, l), max(j, l))
                    if j == l:
                        coeff[xi[jl]] = coeff.get(xi[jl], 0.0) + v.real
                    else:
                        sgn = 1 if j < l else -1
                        coeff[xi[jl]] = coeff.get(xi[jl], 0.0) + v.real
                        coeff[yi[jl]] = coeff.get(yi[jl], 0.0) + sgn * (-v.imag)
        rows.append((coeff, quartic[alpha]))
    return rows, nvar, layouts, d


def exact_solve_and_refine(rows, nvar, d, layouts, den=10 ** 9):
    """Find a rational solution of A x = b near the numerical SDP solution."""
    import cvxpy as cp
    x = cp.Variable(nvar)
    cons = []
    for coeff, rhs in rows:
        if not coeff:
            continue
        cons.append(sum(c * x[k] for k, c in coeff.items()) == float(rhs))
    for key in layouts:
        off_k, xp, yp = layouts[key]
        X = cp.Variable((d, d), symmetric=True)
        Y = cp.Variable((d, d))
        for t, (i, j) in enumerate(xp):
            cons.append(X[i, j] == x[off_k + t])
        for t, (i, j) in enumerate(yp):
            cons.append(Y[i, j] == x[off_k + len(xp) + t])
            cons.append(Y[j, i] == -x[off_k + len(xp) + t])
        for i in range(d):
            cons.append(Y[i, i] == 0)
        cons.append(cp.bmat([[X, -Y], [Y, X]]) >> 0)
    prob = cp.Problem(cp.Minimize(0), cons)
    prob.solve(solver=cp.CLARABEL)
    if prob.status not in ("optimal", "optimal_inaccurate"):
        return None, prob.status, None
    x0 = np.array(x.value, dtype=float)

    # ---- exact rational linear system -------------------------------------
    nrows = len(rows)
    A = sp.zeros(nrows, nvar)
    b = sp.zeros(nrows, 1)
    for ri, (coeff, rhs) in enumerate(rows):
        for k, c in coeff.items():
            A[ri, k] = sp.Rational(Fraction(c).limit_denominator(10 ** 6))
        b[ri] = sp.Rational(rhs)
    sol, params = A.gauss_jordan_solve(b)
    xvec = sp.Matrix(sol)
    free_syms = list(params)
    subs0 = {s: sp.Integer(0) for s in free_syms}
    base = xvec.subs(subs0)
    if free_syms:
        J = xvec.jacobian(free_syms)
        Jf = np.array(J.tolist(), dtype=float)
        bf = np.array(base.tolist(), dtype=float).reshape(-1)
        tv = np.linalg.lstsq(Jf, x0 - bf, rcond=None)[0]
        subs = {s: sp.Rational(Fraction(float(t)).limit_denominator(den))
                for s, t in zip(free_syms, tv)}
    else:
        subs = {}
    xr = xvec.subs(subs)
    xr = [Fraction(int(sp.Rational(v).p), int(sp.Rational(v).q)) for v in xr]
    return xr, prob.status, (A, b)


def ldl_pos_def(M):
    """Exact rational check that the Hermitian matrix M (list of lists of
    complex-as-(re,im) Fractions) is positive definite: all leading pivots>0."""
    n = len(M)
    if n == 0:
        return True
    def q(z):
        return z if isinstance(z, tuple) else (Fraction(z), Fraction(0))
    A = [[q(M[i][j]) for j in range(n)] for i in range(n)]
    for k in range(n):
        piv = A[k][k][0]
        if piv <= 0:
            return False
        for i in range(k + 1, n):
            f = (A[i][k][0] / piv, A[i][k][1] / piv)
            for j in range(k, n):
                ar, ai = A[k][j]
                br, bi = f
                cr, ci = A[i][j]
                A[i][j] = (cr - (br * ar - bi * ai), ci - (br * ai + bi * ar))
    return True


def main():
    Res = {}
    for d in (2, 3):
        spectrum = [Fraction(1), Fraction(2)] if d == 2 else [Fraction(1), Fraction(2), Fraction(4)]
        for n in (4, 8):
            rows, nvar, layouts, _ = build(d, spectrum, n)
            xr, status, _ = exact_solve_and_refine(rows, nvar, d, layouts)
            entry = {"sdp_status": status, "nvar": nvar, "neq": len(rows)}
            if xr is None:
                entry["exact"] = "no rational refinement (solver status)"
            else:
                # exact verification of A x = b
                ok = True
                for coeff, rhs in rows:
                    s = Fraction(0)
                    for k, c in coeff.items():
                        s += Fraction(c).limit_denominator(10 ** 6) * xr[k]
                    if s != Fraction(rhs):
                        ok = False
                        break
                entry["A_x_eq_b_exact"] = ok
                pd = True
                for key, (off_k, xp, yp) in layouts.items():
                    dd = len(xp)
                    G = [[None] * d for _ in range(d)]
                    for t, (i, j) in enumerate(xp):
                        v = xr[off_k + t]
                        G[i][j] = (v, Fraction(0))
                        G[j][i] = (v, Fraction(0))
                    for t, (i, j) in enumerate(yp):
                        v = xr[off_k + len(xp) + t]
                        G[i][j] = (G[i][j][0], v)
                        G[j][i] = (G[j][i][0], -v)
                    pd &= ldl_pos_def(G)
                entry["all_blocks_pos_def"] = pd
                entry["certified"] = bool(ok and pd)
            print(f"  d={d} n={n}: {entry}", flush=True)
            Res[f"d{d}_n{n}"] = entry
    with open(os.path.join(OUT, "probe7_exact_gram.json"), "w") as f:
        json.dump(Res, f, indent=1, default=str)


if __name__ == "__main__":
    main()
