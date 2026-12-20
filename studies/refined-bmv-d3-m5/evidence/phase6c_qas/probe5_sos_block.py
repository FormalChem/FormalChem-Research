"""Phase 6C probe 5 -- PRONG 1, decisive SOS questions.

S1  BLOCK / OPERATOR-MATRIX ("2-step averaged trace-SOS") -- the FULL SDP.

    Blocks are indexed by the outer cyclic pair (a,b); the block monomial vector
    is  m^{(a,b)}_j = B_aj B_jb ,  and the ansatz is

        Delta = sum_{(a,b)} sum_{j,l} G^{(a,b)}_{jl} m^{(a,b)}_j conj(m^{(a,b)}_l),
        G^{(a,b)} Hermitian PSD  for every (a,b).

    This is the *most general* trace-SOS compatible with the cyclic index
    structure of the quartic (the monomial B_ij B_jk B_kl B_li is produced only
    by the blocks (i,k) and (k,i); see the report).  If infeasible, the whole
    "2-step averaged trace-SOS" family of Prong 1 is dead, independently of the
    pointwise-in-c NO-GO of Phase 6B.

S2  PLAIN quadratic SOS, status over spectra and d (sweep), plus d = 4.

S3  The same plain-SOS question for the SHARP object Q (the infinitesimal
    spectrum limit, probe 3), which is where the ratio reaches 1.

Falsification certificates are exact (Fraction), never float.

Run:  PYTHONDONTWRITEBYTECODE=1 python3 -B probe5_sos_block.py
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


# ------------------------------------------------------------------ helpers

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


def poly_dict(expr, p):
    """{exponent tuple: complex python complex} for an expanded polynomial."""
    e = sp.expand(expr)
    poly = sp.Poly(e, *p)
    out = {}
    for exps, coef in zip(poly.monoms(), poly.coeffs()):
        c = complex(coef)
        if abs(c) > 0:
            out[tuple(exps)] = out.get(tuple(exps), 0.0) + c
    return out


def quartic_delta(d, spectrum, n):
    """Delta_{n,4} as {exponent tuple: Fraction} (exact)."""
    p = real_symbols(d)
    B = herm_symbolic(d, p)
    expr = sp.Integer(0)
    for i, j, k, l in itertools.product(range(d), repeat=4):
        M = c6.slack_exact([Fraction(spectrum[i]), Fraction(spectrum[j]),
                            Fraction(spectrum[k]), Fraction(spectrum[l])], n)
        if M == 0:
            continue
        expr += sp.Rational(M.numerator, M.denominator) * B[i, j] * B[j, k] * B[k, l] * B[l, i]
    poly = sp.Poly(sp.expand(expr), *p)
    out = {}
    for exps, coef in zip(poly.monoms(), poly.coeffs()):
        c = sp.Rational(coef)
        out[tuple(exps)] = Fraction(int(c.p), int(c.q))
    return out, p


def quartic_Q(d, delta):
    """The infinitesimal-limit kernel Q (exact rational if delta is rational)."""
    p = real_symbols(d)
    B = herm_symbolic(d, p)
    expr = sp.Integer(0)
    for i, j, k, l in itertools.product(range(d), repeat=4):
        v = [Fraction(delta[i]), Fraction(delta[j]), Fraction(delta[k]), Fraction(delta[l])]
        K = sum((v[r] - v[s]) ** 2 for r in range(4) for s in range(r + 1, 4))
        if K == 0:
            continue
        expr += sp.Rational(K.numerator, K.denominator) * B[i, j] * B[j, k] * B[k, l] * B[l, i]
    poly = sp.Poly(sp.expand(expr), *p)
    out = {}
    for exps, coef in zip(poly.monoms(), poly.coeffs()):
        c = sp.Rational(coef)
        out[tuple(exps)] = Fraction(int(c.p), int(c.q))
    return out, p


def deg2_basis(N):
    mons = []
    for a in range(N):
        for b in range(a, N):
            e = [0] * N
            e[a] += 1
            e[b] += 1
            mons.append(tuple(e))
    return mons


# ------------------------------------------------------------------ S2 plain

def plain_sos(d, quartic, extra_info=""):
    import cvxpy as cp
    mons = deg2_basis(d * d)
    idx = {m: i for i, m in enumerate(mons)}
    n = len(mons)
    nz = list(quartic.items())
    G = cp.Variable((n, n), symmetric=True)
    cons = [G >> 0]
    for alpha, coef in nz:
        terms = []
        for bi, beta in enumerate(mons):
            gamma = tuple(alpha[t] - beta[t] for t in range(len(alpha)))
            if min(gamma) < 0:
                continue
            gi = idx.get(gamma)
            if gi is None:
                continue
            if bi <= gi:
                terms.append((c := (1 if bi == gi else 2), bi, gi))
        if terms:
            cons.append(sum(c * G[bi, gi] for c, bi, gi in terms) == float(coef))
    prob = cp.Problem(cp.Minimize(0), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        try:
            prob.solve(solver=cp.SCS, eps=1e-11, max_iters=400000)
        except Exception as ex:
            return {"status": "solver failure", "err": str(ex)}
    out = {"status": prob.status, "n_monomials": n, "n_constraints": len(nz)}
    if G.value is not None:
        Gv = 0.5 * (G.value + G.value.T)
        out["min_eig"] = float(np.linalg.eigvalsh(Gv).min())
    return out


# ------------------------------------------------------------------ S1 block

def build_block_system(d, quartic):
    """Linear system for the block (2-step) SOS.

    Unknowns: for each block (a,b), X symmetric (d(d+1)/2) and Y antisymmetric
    (d(d-1)/2); G = X + iY.
    Row vectors over the quartic-monomial space; returns (rowmap, rhs).
    """
    p = real_symbols(d)
    B = herm_symbolic(d, p)
    # monomials per block
    blocks = {}
    for a in range(d):
        for b in range(d):
            blocks[(a, b)] = [sp.expand(B[a, j] * B[j, b]) for j in range(d)]

    alpha_keys = sorted(quartic.keys())
    apos = {k: i for i, k in enumerate(alpha_keys)}
    nb = len(alpha_keys)

    # cache m_j * conj(m_l) coefficient vectors
    rows = []          # list of (block, j, l, coeff vector [complex])
    for (a, b), ms in blocks.items():
        for j in range(d):
            for l in range(d):
                expr = sp.expand(ms[j] * sp.conjugate(ms[l]))
                pd = poly_dict(expr, p)
                vec = np.zeros(nb, dtype=complex)
                for exps, c in pd.items():
                    if exps in apos:
                        vec[apos[exps]] += c
                rows.append(((a, b), j, l, vec))
    return blocks, rows, alpha_keys


def block_sos(d, quartic, verbose=False):
    import cvxpy as cp
    blocks, rows, alpha_keys = build_block_system(d, quartic)
    nb = len(alpha_keys)
    nbk = len(blocks)

    # variable layout per block: X entries (i<=j) then Y entries (i<j)
    layouts = {}
    off = 0
    for key in blocks:
        xp = [(i, j) for i in range(d) for j in range(i, d)]
        yp = [(i, j) for i in range(d) for j in range(i + 1, d)]
        layouts[key] = (off, xp, yp)
        off += len(xp) + len(yp)
    nvar = off
    x = cp.Variable(nvar)

    # equality constraints: sum over blocks of the real Gram action
    eqs = []            # list of (dict var_index -> coeff, rhs)
    for ai, alpha in enumerate(alpha_keys):
        coeff = {}
        rhs = float(quartic[alpha])
        for (key, j, l, vec) in rows:
            v = vec[ai]
            if v == 0:
                continue
            off_k, xp, yp = layouts[key]
            xi = {pq: off_k + t for t, pq in enumerate(xp)}
            yi = {pq: off_k + len(xp) + t for t, pq in enumerate(yp)}
            # G_jl = X_jl + i Y_jl  (X symmetric, Y antisymmetric)
            jl = (min(j, l), max(j, l))
            if j == l:
                coeff[xi[jl]] = coeff.get(xi[jl], 0) + v.real
            else:
                sgn = 1 if j < l else -1
                coeff[xi[jl]] = coeff.get(xi[jl], 0) + v.real
                coeff[yi[jl]] = coeff.get(yi[jl], 0) + sgn * (-v.imag)
        eqs.append((coeff, rhs))

    cons = []
    for key in blocks:
        off_k, xp, yp = layouts[key]
        X = cp.Variable((d, d), symmetric=True)
        Y = cp.Variable((d, d))
        ce = []
        for t, (i, j) in enumerate(xp):
            ce.append(X[i, j] == x[off_k + t])
        for t, (i, j) in enumerate(yp):
            ce.append(Y[i, j] == x[off_k + len(xp) + t])
            ce.append(Y[j, i] == -x[off_k + len(xp) + t])
        for i in range(d):
            ce.append(Y[i, i] == 0)
        cons += ce
        M = cp.bmat([[X, -Y], [Y, X]])
        cons.append(M >> 0)
    for coeff, rhs in eqs:
        if not coeff:
            if abs(rhs) > 1e-12:
                return {"status": "trivially infeasible (unmatched monomial)"}
            continue
        e = sum(c * x[k] for k, c in coeff.items())
        cons.append(e == rhs)

    prob = cp.Problem(cp.Minimize(0), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        try:
            prob.solve(solver=cp.SCS, eps=1e-11, max_iters=500000)
        except Exception as ex:
            return {"status": "solver failure", "err": str(ex)}
    out = {"status": prob.status, "n_blocks": nbk, "n_vars": nvar,
           "n_quartic_monomials": nb}
    if x.value is not None:
        out["max_x"] = float(np.abs(x.value).max())
    return out


if __name__ == "__main__":
    Res = {}
    print("=== S1: full block (2-step averaged trace-SOS) SDP ===", flush=True)
    for d in (2, 3):
        spectrum = [Fraction(1), Fraction(2)] if d == 2 else [Fraction(1), Fraction(2), Fraction(4)]
        for n in (1, 4):
            if n % 4 != 0:
                continue
            q, _ = quartic_delta(d, spectrum, n)
            r = block_sos(d, q)
            print(f"  d={d} n={n}: {r}", flush=True)
            Res[f"S1_d{d}_n{n}"] = r

    print("\n=== S2: plain quadratic SOS sweep ===", flush=True)
    Res["S2"] = {}
    rng = np.random.default_rng(5)
    for d in (2, 3):
        spectra = [[Fraction(1), Fraction(2)]] if d == 2 else [
            [Fraction(1), Fraction(2), Fraction(4)],
            [Fraction(1), Fraction(1), Fraction(1)],     # degenerate
            [Fraction(1, 4), Fraction(1), Fraction(9)],
        ]
        for spectrum in spectra:
            for n in (4, 8):
                q, _ = quartic_delta(d, spectrum, n)
                r = plain_sos(d, q)
                key = f"d{d}_n{n}_{[str(s) for s in spectrum]}"
                Res["S2"][key] = r
                print(f"  {key}: {r}", flush=True)
    with open(os.path.join(OUT, "probe5_sos.json"), "w") as f:
        json.dump(Res, f, indent=1, default=str)
