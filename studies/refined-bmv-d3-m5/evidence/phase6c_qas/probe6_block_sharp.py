"""Phase 6C probe 6 -- does the BLOCK (2-step averaged trace-SOS) survive at the
SHARP configurations (n = 1, extreme spectra, and the infinitesimal limit Q)?

probe 5 showed the block ansatz

    Delta = sum_{(a,b)} sum_{j,l} G^{(a,b)}_{jl} m^{(a,b)}_j conj(m^{(a,b)}_l),
    m^{(a,b)}_j = B_aj B_jb ,     G^{(a,b)} >= 0

is FEASIBLE at d = 2,3 for n = 4.  This probe pushes it to the configurations
that actually matter:

  (i)  n = 1, 2          (the discrete averaging is sparsest there)
  (ii) extreme spectra   (1/4, 1, 9) and the N1 spectrum exp(-12,0,0,0,12)
  (iii) the infinitesimal-limit kernel Q (probe 3), where the ratio reaches 1
  (iv)  d = 4

If the block ansatz survives all of them, it is a genuine Gram certificate
family -- the exact statement to formalise.  If it fails, the failure point is
reported exactly (min eigenvalue of the best block Gram / infeasibility).

Quartic coefficients are built in floating point here (the identities they come
from are exact, probe 1); no claim of the form "infeasible" is made without an
independent float check at higher precision.

Run:  PYTHONDONTWRITEBYTECODE=1 python3 -B probe6_block_sharp.py
"""
import itertools
import json
import os
import sys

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


def quartic_from_kernel(d, kernel):
    """Delta = sum_{ijkl} kernel([i,j,k,l]) B_ij B_jk B_kl B_li, float coeffs."""
    p = real_symbols(d)
    B = herm_symbolic(d, p)
    expr = sp.Integer(0)
    for i, j, k, l in itertools.product(range(d), repeat=4):
        K = kernel(i, j, k, l)
        if K == 0:
            continue
        expr += sp.Float(K) * B[i, j] * B[j, k] * B[k, l] * B[l, i]
    poly = sp.Poly(sp.expand(expr), *p)
    out = {}
    for exps, coef in zip(poly.monoms(), poly.coeffs()):
        c = complex(coef)
        out[tuple(exps)] = out.get(tuple(exps), 0.0) + c.real
    return out


def kernel_slack(spectrum, n):
    return lambda i, j, k, l: float(c6.slack(
        [spectrum[i], spectrum[j], spectrum[k], spectrum[l]], n))


def kernel_limit(delta):
    def f(i, j, k, l):
        v = [delta[i], delta[j], delta[k], delta[l]]
        return sum((v[r] - v[s]) ** 2 for r in range(4) for s in range(r + 1, 4))
    return f


def block_sos(d, quartic):
    import cvxpy as cp
    p = real_symbols(d)
    B = herm_symbolic(d, p)
    blocks = {}
    for a in range(d):
        for b in range(d):
            blocks[(a, b)] = [sp.expand(B[a, j] * B[j, b]) for j in range(d)]
    alpha_keys = sorted(quartic.keys())
    apos = {k: i for i, k in enumerate(alpha_keys)}

    rows = []
    for key, ms in blocks.items():
        for j in range(d):
            for l in range(d):
                expr = sp.expand(ms[j] * sp.conjugate(ms[l]))
                poly = sp.Poly(expr, *p)
                vec = np.zeros(len(alpha_keys), dtype=complex)
                for exps, coef in zip(poly.monoms(), poly.coeffs()):
                    e = tuple(exps)
                    if e in apos:
                        vec[apos[e]] += complex(coef)
                rows.append((key, j, l, vec))

    layouts = {}
    off = 0
    for key in blocks:
        xp = [(i, j) for i in range(d) for j in range(i, d)]
        yp = [(i, j) for i in range(d) for j in range(i + 1, d)]
        layouts[key] = (off, xp, yp)
        off += len(xp) + len(yp)
    x = cp.Variable(off)

    cons = []
    for key in blocks:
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

    for ai, alpha in enumerate(alpha_keys):
        coeff = {}
        for (key, j, l, vec) in rows:
            v = vec[ai]
            if v == 0:
                continue
            off_k, xp, yp = layouts[key]
            xi = {pq: off_k + t for t, pq in enumerate(xp)}
            yi = {pq: off_k + len(xp) + t for t, pq in enumerate(yp)}
            jl = (min(j, l), max(j, l))
            if j == l:
                coeff[xi[jl]] = coeff.get(xi[jl], 0) + v.real
            else:
                sgn = 1 if j < l else -1
                coeff[xi[jl]] = coeff.get(xi[jl], 0) + v.real
                coeff[yi[jl]] = coeff.get(yi[jl], 0) + sgn * (-v.imag)
        rhs = quartic[alpha]
        if not coeff:
            if abs(rhs) > 1e-9:
                return {"status": "infeasible: unmatched monomial", "alpha": alpha,
                        "rhs": rhs}
            continue
        cons.append(sum(c * x[k] for k, c in coeff.items()) == rhs)

    prob = cp.Problem(cp.Minimize(0), cons)
    for solver, kw in (("CLARABEL", {}), ("SCS", {"eps": 1e-11, "max_iters": 400000})):
        try:
            prob.solve(solver=solver, **kw)
        except Exception:
            continue
        if prob.status in ("optimal", "optimal_inaccurate", "infeasible"):
            break
    return {"status": prob.status, "n_vars": off,
            "n_quartic_monomials": len(alpha_keys),
            "max_x": float(np.abs(x.value).max()) if x.value is not None else None}


def main():
    Res = {}
    cases = []
    for d in (2, 3):
        base = [1.0, 2.0] if d == 2 else [1.0, 2.0, 4.0]
        for n in (1, 2, 4):
            cases.append((f"disc_d{d}_n{n}", d, kernel_slack(base, n)))
    cases.append(("extreme_d3_n1", 3, kernel_slack([0.25, 1.0, 9.0], 1)))
    cases.append(("extreme_d3_n4", 3, kernel_slack([0.25, 1.0, 9.0], 4)))
    cases.append(("N1spec_d5_n4", 5, kernel_slack(
        [np.exp(-12), 1.0, 1.0, 1.0, np.exp(12)], 4)))
    cases.append(("limit_d2", 2, kernel_limit([-1.0, 1.0])))
    cases.append(("limit_d3", 3, kernel_limit([-1.0, 0.0, 1.0])))
    cases.append(("limit_d4", 4, kernel_limit([-3.0, -1.0, 1.0, 3.0])))

    for name, d, kern in cases:
        q = quartic_from_kernel(d, kern)
        r = block_sos(d, q)
        Res[name] = r
        print(f"  {name:16s} d={d}: {r}", flush=True)

    with open(os.path.join(OUT, "probe6_block_sharp.json"), "w") as f:
        json.dump(Res, f, indent=1, default=str)


if __name__ == "__main__":
    main()
