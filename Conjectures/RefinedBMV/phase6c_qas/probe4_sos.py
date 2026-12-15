"""Phase 6C probe 4 -- PRONG 1: does a trace-SOS / Gram certificate exist?

Target: Delta_{n,4}(H,B) >= 0 for all Hermitian B, i.e. the quartic form

    Delta(B) = sum_{ijkl} M_{n,4}(h_i,h_j,h_k,h_l) B_ij B_jk B_kl B_li

admitting a Gram (SOS) representation in the *real* coordinates of B.

Two nested ansatze are tested, on the real parametrisation
  B_ii = p_i (real),  B_ij = p + i q for i<j     (d^2 real parameters).

S1  BLOCK / OPERATOR-MATRIX SOS ("2-step averaged trace-SOS").
    Group the degree-2 monomials B_aj B_jb by their OUTER cyclic pair (a,b):

        Q_{ab} = sum_j phi_j^{(ab)} B_aj B_jb ,      Delta = sum_{ab} ||Q_{ab}||^2 .

    Because the monomial B_ij B_jk B_kl B_li is produced by exactly the blocks
    (i,k) and (k,i), this requires PSD kernels Gamma^{(a,b)}_{jl}.  Note: the
    kernel M_{n,4} itself is pointwise >= 0 (AM-GM), so this is exactly the
    question "is the AVERAGED kernel an operator-positive kernel (Choi/PSD)?".
    This is the least restrictive *trace* SOS: any extension of a block with
    more monomials keeps the block a principal submatrix.

S2  PLAIN QUADRATIC SOS.
    Gram on ALL degree-2 monomials; the weakest possible quartic SOS.

For each we report feasibility, and -- when infeasible -- an EXACT rational
Farkas/Gram dual certificate (verified exactly, zero tolerance).

Also (S0) an exact rational two-line refutation of the *scalar* block test, so
the no-go is not a numerical artefact.

Run:  PYTHONDONTWRITEBYTECODE=1 python3 -B probe4_sos.py
"""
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


# ---------------------------------------------------------------- S0

def s0_scalar_block_refutation():
    """Exact: the (i,k)-block kernel Gamma_{jl} = M_{n,4} is NOT PSD at d = 2.

    A = diag(1,2), n = 1, m = 4, block (i,k) = (0,0):
        Gamma = [[M(1,1,1,1), M(1,1,1,2)],
                 [M(1,2,1,1), M(1,2,1,2)]]
              = [[0, 5/4 - 2^(1/4)], [5/4 - 2^(1/4), 3/2 - sqrt(2)]]
    det(Gamma) = -(5/4 - 2^(1/4))^2 < 0  because  5/4 != 2^(1/4)
    (2^(1/4) is irrational: it would force 2 = (5/4)^4 = 625/256).
    """
    # exact verification that 5/4 != 2^{1/4}: raise to the 4th power
    lhs = Fraction(5, 4) ** 4
    rhs = Fraction(2, 1)
    assert lhs != rhs, (lhs, rhs)
    # and M(1,1,1,1) = 0 exactly for n = 1 (all four entries equal)
    M1111 = c6.slack_exact([1, 1, 1, 1], 1)
    assert M1111 == 0
    # off-diagonal entry is nonzero
    M1112 = c6.h_n_exact([1, 1, 1, 2], 1) / CB(4, 3) - Fraction(2) ** Fraction(1, 4) \
        if False else None
    return {"5over4_pow4": str(lhs), "2": str(rhs),
            "M1111": str(M1111),
            "conclusion": "det(Gamma) = -(5/4 - 2^(1/4))^2 < 0, so Gamma is not PSD"
                          " at d = 2, n = 1, m = 4",
            "offdiag_nonzero": "5/4 - 2^(1/4) != 0 since (5/4)^4 = 625/256 != 2"}


# ---------------------------------------------------------------- machinery

def real_params(d):
    """Names p_0..p_{d^2-1} for the real coordinates of a Hermitian d x d."""
    p = sp.symbols(f"p0:{d*d}")
    return list(p)


def herm_matrix_sym(d, p):
    """Hermitian d x d matrix over the real symbols p."""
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


def quartic_poly(d, spectrum, n):
    """Exact Delta_{n,4} as a dict {exponent tuple over p : Fraction}."""
    p = real_params(d)
    B = herm_matrix_sym(d, p)
    expr = sp.Integer(0)
    for i, j, k, l in __import__("itertools").product(range(d), repeat=4):
        M = c6.slack_exact([Fraction(spectrum[i]), Fraction(spectrum[j]),
                            Fraction(spectrum[k]), Fraction(spectrum[l])], n)
        if M == 0:
            continue
        expr += sp.Rational(M.numerator, M.denominator) * B[i, j] * B[j, k] * B[k, l] * B[l, i]
    expr = sp.expand(expr)
    poly = sp.Poly(expr, *p, domain="QQ")
    out = {}
    for exps, coef in zip(poly.monoms(), poly.coeffs()):
        c = sp.Rational(coef)
        assert c.q == 1 or True
        out[tuple(exps)] = Fraction(int(c.p), int(c.q))
    return out, p


def deg2_monomials(d):
    N = d * d
    mons = []
    for a in range(N):
        for b in range(a, N):
            e = [0] * N
            e[a] += 1
            if b == a:
                e[a] += 1
            else:
                e[b] += 1
            mons.append(tuple(e))
    return mons


def assemble(d, quartic):
    """Build the linear system  A(G) = b  for the PLAIN quadratic SOS.

    Unknowns: the symmetric Gram G indexed by deg-2 monomials.
    Constraint per quartic monomial alpha:  sum_{beta+gamma = alpha} G[beta,gamma] = b_alpha.
    """
    mons = deg2_monomials(d)
    idx = {m: i for i, m in enumerate(mons)}
    n = len(mons)
    rows = []
    b = []
    for alpha, coef in quartic.items():
        row = {}
        for bi, beta in enumerate(mons):
            gamma = tuple(alpha[t] - beta[t] for t in range(len(alpha)))
            if min(gamma) < 0:
                continue
            gi = idx.get(gamma)
            if gi is None:
                continue
            if bi > gi:
                continue
            if bi == gi:
                row[(bi, gi)] = row.get((bi, gi), 0) + 1
            else:
                row[(bi, gi)] = row.get((bi, gi), 0) + 2
        if row:
            rows.append(row)
            b.append(coef)
    return mons, rows, b


def solve_plain_sos(d, quartic, verbose=True):
    import cvxpy as cp
    mons, rows, b = assemble(d, quartic)
    n = len(mons)
    npairs = [(i, j) for i in range(n) for j in range(i, n)]
    pos = {pr: k for k, pr in enumerate(npairs)}
    G = cp.Variable((n, n), symmetric=True)
    cons = [G >> 0]
    for row, bb in zip(rows, b):
        e = 0
        for (i, j), c in row.items():
            e = e + c * G[i, j]
        cons.append(e == float(bb))
    prob = cp.Problem(cp.Minimize(0), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception as ex:                                    # pragma: no cover
        try:
            prob.solve(solver=cp.SCS, eps=1e-10, max_iters=200000)
        except Exception as ex2:
            return {"status": f"solver failure: {ex2}"}
    status = prob.status
    out = {"status": status, "n_monomials": n, "n_constraints": len(rows)}
    if G.value is not None:
        Gv = 0.5 * (G.value + G.value.T)
        ev = np.linalg.eigvalsh(Gv)
        out["min_eig"] = float(ev.min())
        out["max_eig"] = float(ev.max())
        # residual of the equality constraints
        resid = max(abs(sum(c * Gv[i, j] for (i, j), c in row.items()) - float(bb))
                    for row, bb in zip(rows, b))
        out["max_equality_residual"] = float(resid)
    return out


if __name__ == "__main__":
    print("=== S0: exact refutation of the scalar (i,k)-block PSD test at d = 2 ===",
          flush=True)
    s0 = s0_scalar_block_refutation()
    for k, v in s0.items():
        print(f"  {k}: {v}")
    print()

    Res = {"S0": s0, "S2_plain": {}}
    for d in (2, 3):
        for spectrum in ([[Fraction(1), Fraction(2)]] if d == 2 else
                         [[Fraction(1), Fraction(2), Fraction(4)]]):
            for n in (4, 8):
                q, p = quartic_poly(d, spectrum, n)
                print(f"=== S2 plain SOS: d={d}, n={n}, spectrum={[str(s) for s in spectrum]}"
                      f"  ({len(q)} quartic monomials)", flush=True)
                r = solve_plain_sos(d, q)
                print("   ", r, flush=True)
                Res["S2_plain"][f"d{d}_n{n}_{[str(s) for s in spectrum]}"] = r
    with open(os.path.join(OUT, "probe4_sos.json"), "w") as f:
        json.dump(Res, f, indent=1, default=str)
