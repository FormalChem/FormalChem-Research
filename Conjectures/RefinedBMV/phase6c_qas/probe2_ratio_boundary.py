"""Phase 6C probe 2 -- PRONG 2: the sharp §3.2 averaged orbital-ratio boundary.

For m = 4 the ratio of PHASE6_DESIGN.md §3.2 is exactly computable from the
dihedral-orbit decomposition

    Delta_{n,4} = sum_O Slack_O A_O,     R_4 = (sum_{A_O<0} |A_O| Slack_O) /
                                                (sum_{A_O>0}  A_O  Slack_O)

and  Delta = (1-R)/(1+R) * sum_O |A_O| Slack_O,  so  R_4 > 1  <=>  Delta < 0.
R_4 > 1 would be an immediate certified counterexample.

For general m >= 5 orbit enumeration is infeasible, so the margin is the
dimensionless defect  dhat = Delta_{n,m} / |Re Tr((A^{n/m}B)^m)|  with Delta
evaluated through the (probe-1-verified) generating function
C(n+m-1,m-1)^{-1}[z^n] Tr(((I-zA)^{-1}B)^m) at cost O(m d^3 n^2).

Both H = diag(h) and B are optimised, for
    original_psd                (B = L L^* >= 0)
    even_indefinite_relaxation  (any Hermitian B)

Run:  PYTHONDONTWRITEBYTECODE=1 python3 -B probe2_ratio_boundary.py
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import common6c as c6

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "out")
os.makedirs(OUT, exist_ok=True)
CB = __import__("math").comb


# ------------------------------------------------------- general-m Delta

def series_tr_pow(a, B, m, n):
    """[z^n] Tr(((I-zA)^{-1} B)^m), A = diag(a)."""
    d = len(a)
    Mr = []
    Ap = np.ones(d)
    for _ in range(n + 1):
        Mr.append(Ap[:, None] * B)
        Ap = Ap * a
    P = [np.eye(d, dtype=complex)] + [np.zeros((d, d), dtype=complex) for _ in range(n)]
    for _ in range(m):
        Q = [np.zeros((d, d), dtype=complex) for _ in range(n + 1)]
        for p in range(n + 1):
            Mp = Mr[p]
            for q in range(n + 1 - p):
                Q[p + q] += Mp @ P[q]
        P = Q
    return np.trace(P[n])


def delta_general(a, B, n, m):
    Am = a ** (n / m)
    Y = Am[:, None] * B
    P = np.eye(len(a), dtype=complex)
    for _ in range(m):
        P = P @ Y
    lhs = float(np.trace(P).real)
    w = series_tr_pow(a, B, m, n) / CB(n + m - 1, m - 1)
    return float(w.real) - lhs, lhs


# ------------------------------------------------------- parameterisation

def unpack(theta, d, kind):
    h = np.concatenate([theta[:d - 1], [0.0]])
    x = theta[d - 1:]
    B = c6.psd_vector(x, d) if kind == "psd" else c6.herm_vector(x, d)
    return h, B


def _spec(a, h):
    return np.exp(h - h.max())


def optimise_m4(d, n, kind, fav, restarts=12, seed=0, maxiter=300):
    rng = np.random.default_rng(seed)

    def obj(th):
        h, B = unpack(th, d, kind)
        a = _spec(None, h)
        tot, pos, neg, _, _ = fav.eval(a, B, n)
        return (tot / (pos + neg)) if (pos + neg) > 0 else 0.0

    best = (np.inf, None)
    starts = []
    for spread in (2.0, 6.0, 12.0, 24.0):
        h = np.zeros(d)
        h[0], h[-1] = -spread, spread
        starts.append(h)
        starts.append(np.linspace(-spread, spread, d))
    for h in starts:
        th0 = np.concatenate([h[:d - 1], rng.normal(0, 0.6, d * d)])
        r = minimize(obj, th0, method="L-BFGS-B",
                     options={"maxiter": maxiter, "maxfun": 25 * maxiter})
        if r.fun < best[0]:
            best = (r.fun, r.x)
    for _ in range(restarts):
        h = rng.normal(0, 5.0, d)
        th0 = np.concatenate([h[:d - 1], rng.normal(0, 1.0, d * d)])
        r = minimize(obj, th0, method="L-BFGS-B",
                     options={"maxiter": maxiter, "maxfun": 25 * maxiter})
        if r.fun < best[0]:
            best = (r.fun, r.x)
    return best


def optimise_general(d, n, m, kind, restarts=8, seed=0, maxiter=250):
    rng = np.random.default_rng(seed)

    def obj(th):
        h, B = unpack(th, d, kind)
        a = _spec(None, h)
        D, lhs = delta_general(a, B, n, m)
        return D / max(abs(lhs), 1e-300)

    best = (np.inf, None)
    for spread in (2.0, 6.0, 12.0):
        h = np.linspace(-spread, spread, d)
        th0 = np.concatenate([h[:d - 1], rng.normal(0, 0.6, d * d)])
        r = minimize(obj, th0, method="L-BFGS-B",
                     options={"maxiter": maxiter, "maxfun": 25 * maxiter})
        if r.fun < best[0]:
            best = (r.fun, r.x)
    for _ in range(restarts):
        h = rng.normal(0, 5.0, d)
        th0 = np.concatenate([h[:d - 1], rng.normal(0, 1.0, d * d)])
        r = minimize(obj, th0, method="L-BFGS-B",
                     options={"maxiter": maxiter, "maxfun": 25 * maxiter})
        if r.fun < best[0]:
            best = (r.fun, r.x)
    return best


def n1_spectrum_check(fav, n):
    """Delta and R at the exact N1 witness H = diag(-12,0,0,0,12) and its B."""
    H = [-12, 0, 0, 0, 12]
    a = [float(np.exp(x)) for x in H]
    B = np.zeros((5, 5), dtype=complex)
    ent = [
        [(-1, 0), (-1, 1), (1, 1), (0, -1), (1, 1)],
        [(-1, -1), (0, 0), (0, -1), (1, 0), (-1, 1)],
        [(1, -1), (0, 1), (-1, 0), (0, 1), (-1, 0)],
        [(0, 1), (1, 0), (0, -1), (-1, 0), (0, -1)],
        [(1, -1), (-1, -1), (-1, 0), (0, 1), (1, 0)],
    ]
    for i in range(5):
        for j in range(5):
            re, im = ent[i][j]
            B[i, j] = complex(re, im)
    tot, pos, neg, A, sl = fav.eval(a, B, n)
    return {"Delta": tot, "pos": pos, "neg": neg, "R": neg / pos if pos > 0 else np.inf}


def main():
    t0 = time.time()
    Res = {"m4_ratio": {}, "general_m_dhat": {}, "n1_witness": {}}

    print("=== Prong 2A: exact §3.2 ratio R_4 (m=4), optimised over H and B ===",
          flush=True)
    for d in (5, 6, 7, 8):
        fav = c6.M4Fast(d)
        for n in (1, 2, 4, 8):
            for kind in ("psd", "herm"):
                val, x = optimise_m4(d, n, kind, fav, restarts=10,
                                     seed=31 * d + 7 * n)
                h, B = unpack(x, d, kind)
                a = _spec(None, h)
                tot, pos, neg, A, sl = fav.eval(a, B, n)
                R = neg / pos if pos > 0 else np.inf
                key = f"d{d}_n{n}_{kind}"
                Res["m4_ratio"][key] = {
                    "R": R, "delta": tot / (pos + neg), "Delta": tot,
                    "h": list(h), "spectrum": list(a),
                    "B_re": B.real.tolist(), "B_im": B.imag.tolist()}
                print(f"  d={d} n={n} {kind:5s}: R = {R:.9f}  "
                      f"delta = {tot/(pos+neg):+.4e}   [{time.time()-t0:.0f}s]",
                      flush=True)
        print(f"   [d={d} done, {time.time()-t0:.0f}s]", flush=True)

    fav5 = c6.M4Fast(5)
    for n in (1, 2, 4, 8):
        Res["n1_witness"][f"n{n}"] = n1_spectrum_check(fav5, n)
        print(f"  N1 witness n={n}: {Res['n1_witness'][f'n{n}']}", flush=True)

    print("\n=== Prong 2B: dimensionless defect, m = 6,8,10,12 ===", flush=True)
    for m in (6, 8, 10, 12):
        for d in (5, 6, 7, 8):
            for n in (1, 2, 4):
                for kind in ("psd", "herm"):
                    val, x = optimise_general(d, n, m, kind, restarts=6,
                                              seed=1000 * m + d + n)
                    h, B = unpack(x, d, kind)
                    a = _spec(None, h)
                    D, lhs = delta_general(a, B, n, m)
                    key = f"m{m}_d{d}_n{n}_{kind}"
                    Res["general_m_dhat"][key] = {
                        "dhat": D / max(abs(lhs), 1e-300), "Delta": D,
                        "lhs": lhs, "h": list(h)}
                    print(f"  m={m:2d} d={d} n={n} {kind:5s}: dhat = "
                          f"{D/max(abs(lhs),1e-300):+.4e}   [{time.time()-t0:.0f}s]",
                          flush=True)
        print(f"   [m={m} done, {time.time()-t0:.0f}s]", flush=True)

    with open(os.path.join(OUT, "probe2_ratio.json"), "w") as f:
        json.dump(Res, f, indent=1, default=float)

    Rmax = max(v["R"] for v in Res["m4_ratio"].values())
    dmin = min(v["dhat"] for v in Res["general_m_dhat"].values())
    print("\n=== SUMMARY ===")
    print(f"  sup R_4  (m=4, d<=8, n<=8, both B classes): {Rmax:.9f}  (<1 ? {Rmax<1})")
    print(f"  inf dhat (m=6..12, d<=8): {dmin:+.6e}  (>0 ? {dmin>0})")
    Res["summary"] = {"sup_R4": Rmax, "inf_dhat": dmin}
    with open(os.path.join(OUT, "probe2_ratio.json"), "w") as f:
        json.dump(Res, f, indent=1, default=float)


if __name__ == "__main__":
    main()
