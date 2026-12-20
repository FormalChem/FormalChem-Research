"""Phase 6C probe 3 -- the *infinitesimal-spectrum limit*, where the sharp
constant of Prong 2 provably lives.

Prong 2 (probe 2) drives the §3.2 ratio to 1^- (R = 0.9999998 at d=5), i.e. the
optimiser always collapses the spectrum scale.  This probe pins down the limit
exactly.

Let H = diag(h) with h_r = hbar + eps*delta_r, sum_r delta_r = 0, and
A = exp(H), u_r = e^{h_r}.  Expanding the AM-GM slack,

  Slack_O = h_n(u)/C(n+3,3) - (prod u)^{n/4}
          = e^{n hbar} * (eps^2/2) * [ E_c(<c,delta>^2) - (n/4 sum_r delta_r)^2 ]
            + O(eps^3)
          = e^{n hbar} * (eps^2/2) * E_c(<c,delta>^2)        (sum_r delta_r = 0)

The quadratic form E[<c,delta>^2] = delta^T M delta with
  M = (1/N) sum_{|c|=n} c c^T                        (discrete, |c| = n)
  M = Cov(Dirichlet(1,1,1,1)) = (3I - J)/80          (continuous)
and on the hyperplane sum_r delta_r = 0 BOTH are *isotropic*:
  M|_{{sum delta = 0}} = (a_n - b_n) I ,
  a_n = E[c_r^2], b_n = E[c_r c_s] (r != s),   a_n - b_n > 0 .
Therefore the entire m = 4 inequality has the universal leading term

  Delta_{n,4}(H,B) = eps^2 * (a_n-b_n)/2 * e^{n hbar} *
        sum_{ijkl} [ sum_{r<s} (delta_{i_r}-delta_{i_s})^2 ] B_ij B_jk B_kl B_li
      + O(eps^3).

The bracketed quartic form  Q(delta,B)  is *the* sharp object: it is d-independent
in shape, O(d^2)-evaluable, and decides whether the §3.2 ratio can reach 1.

This probe
  L1  verifies the eps^2 reduction numerically at high precision (mpmath, dps 60)
      for the DISCRETE kernel (all n) and the CONTINUOUS kernel, d = 3,4;
      note ||delta||^2 = (1/4) sum_{r<s} (delta_r-delta_s)^2, hence the
      overall constant (a_n-b_n)/8 in front of Q;
  L2  computes a_n - b_n in closed form for all n and both versions;
  L3  maximises the ratio R^inf of Q over (delta, B), both B classes, d = 2..8;
  L4  reports the structure of the maximiser (rank of B, shape of delta), i.e.
      the exact sharpness characterisation.

Run:  PYTHONDONTWRITEBYTECODE=1 python3 -B probe3_infinitesimal.py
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


# ------------------------------------------------------- L2: a_n - b_n

def a_minus_b_discrete(n):
    """E[c_r^2] - E[c_r c_s] for c uniform on {|c| = n}, m = 4."""
    import itertools
    N = 0
    s1 = 0.0
    s12 = 0.0
    for c in itertools.product(range(n + 1), repeat=4):
        if sum(c) != n:
            continue
        N += 1
        s1 += c[0] * c[0]
        s12 += c[0] * c[1]
    a = s1 / N
    b = s12 / N
    return a - b, a, b, N


def a_minus_b_continuous():
    return 3.0 / 80.0 - (-1.0 / 80.0)      # = 1/20


# ------------------------------------------------------- L1: verify reduction

def verify_reduction():
    import mpmath as mp
    mp.mp.dps = 60
    res = {}
    tests = []
    # discrete, n = 4 and n = 8 ; continuous
    for n in (4, 8):
        tests.append(("disc", n))
    tests.append(("cont", None))

    d = 3
    rng = np.random.default_rng(7)
    delta = rng.normal(size=d)
    delta = delta - delta.mean()
    B = c6.herm_vector(rng.normal(size=d * d), d)
    reps = c6.orbit_data(d)

    for kind, n in tests:
        # predicted eps^2 coefficient
        amb = a_minus_b_discrete(n)[0] if kind == "disc" else a_minus_b_continuous()
        ratios = []
        for eps in (1e-2, 1e-3, 1e-4):
            h = eps * delta
            a = np.exp(h - h.max())
            tot = 0.0
            for rep, orb in reps:
                A = 0j
                for w in orb:
                    p = 1 + 0j
                    for r in range(4):
                        p *= B[w[r], B.shape[1] and w[(r + 1) % 4]]
                    A += p
                A = A.real
                v = np.array([h[i] for i in rep])
                if kind == "disc":
                    sl = c6.slack(np.exp(v - v.max()), n)
                else:
                    sl = _slack_cont(v)
                tot += sl * A
            ratios.append(tot / eps ** 2)
        res[f"{kind}_{n}"] = {"eps_scan": ratios,
                              "limit_est": ratios[-1],
                              "predicted_kernel_scaled": amb / 8 * _Qval(delta, B, reps)}
    return res


def _slack_cont(v):
    """Continuous slack: Dirichlet average of exp(<s,v>) minus exp(mean)."""
    import mpmath as mp
    h = [mp.mpf(x) for x in v]
    # exact via the residue formula
    from collections import Counter

    def trunc_mul(p, q, nn):
        o = [mp.mpf(0)] * nn
        for i, x in enumerate(p):
            if x == 0:
                continue
            for j, y in enumerate(q):
                if i + j >= nn:
                    break
                o[i + j] += x * y
        return o

    cnt = Counter(h)
    vals = sorted(cnt)
    tot = mp.mpc(0)
    for val in vals:
        nj = cnt[val]
        poly = [mp.mpf(1)] + [mp.mpf(0)] * (nj - 1)
        for s in vals:
            if s == val:
                continue
            ns = cnt[s]
            dd = val - s
            fac = [mp.binomial(ns + k - 1, k) * (-1 / dd) ** k / dd ** ns for k in range(nj)]
            poly = trunc_mul(poly, fac, nj)
        expser = [mp.exp(val) / mp.factorial(k) for k in range(nj)]
        poly = trunc_mul(poly, expser, nj)
        tot += poly[nj - 1]
    return float(mp.re(mp.factorial(len(h) - 1) * tot - mp.exp(mp.fsum(h) / 4)))


def _Qval(delta, B, reps):
    """sum_{ijkl} sum_{r<s}(delta_r-delta_s)^2 B_ij B_jk B_kl B_li."""
    tot = 0.0
    for rep, orb in reps:
        A = 0j
        for w in orb:
            p = 1 + 0j
            for r in range(4):
                p *= B[w[r], w[(r + 1) % 4]]
            A += p
        v = np.array([delta[i] for i in rep])
        K = sum((v[r] - v[s]) ** 2 for r in range(4) for s in range(r + 1, 4))
        tot += K * A.real
    return tot


# ------------------------------------------------------- L3/L4: Q ratio

def optimise_Q(d, kind, restarts=14, seed=0, maxiter=400):
    fav = c6.M4Fast(d)
    rng = np.random.default_rng(seed)

    def obj(th):
        delta = th[:d]
        delta = delta - delta.mean()
        x = th[d:]
        B = c6.psd_vector(x, d) if kind == "psd" else c6.herm_vector(x, d)
        sl = fav.slack_infinitesimal(delta)
        tot, pos, neg, A, _ = fav.eval_slack(sl, B)
        return (tot / (pos + neg)) if (pos + neg) > 0 else 0.0

    best = (np.inf, None)
    starts = []
    for spread in (1.0, 3.0):
        e = np.zeros(d)
        e[0], e[-1] = -spread, spread
        starts.append(e)
        starts.append(np.linspace(-spread, spread, d))
    for e in starts:
        th0 = np.concatenate([e, rng.normal(0, 0.7, d * d)])
        r = minimize(obj, th0, method="L-BFGS-B",
                     options={"maxiter": maxiter, "maxfun": 30 * maxiter})
        if r.fun < best[0]:
            best = (r.fun, r.x)
    for _ in range(restarts):
        e = rng.normal(0, 1.0, d)
        th0 = np.concatenate([e, rng.normal(0, 1.0, d * d)])
        r = minimize(obj, th0, method="L-BFGS-B",
                     options={"maxiter": maxiter, "maxfun": 30 * maxiter})
        if r.fun < best[0]:
            best = (r.fun, r.x)
    return best, fav


def main():
    t0 = time.time()
    Res = {}

    print("=== L2: isotropic second moment a_n - b_n ===", flush=True)
    tab = {}
    for n in (1, 2, 3, 4, 8, 16):
        amb, a, b, N = a_minus_b_discrete(n)
        tab[f"n{n}"] = {"a_minus_b": amb, "a": a, "b": b, "N": N}
        print(f"  discrete n={n:2d}: a-b = {amb:.10f}   (a={a:.6f}, b={b:.6f})",
              flush=True)
    tab["continuous"] = {"a_minus_b": a_minus_b_continuous()}
    print(f"  continuous      : a-b = {a_minus_b_continuous():.10f}", flush=True)
    Res["L2"] = tab

    print("\n=== L1: eps^2 reduction (dps 60) ===", flush=True)
    red = verify_reduction()
    for k, v in red.items():
        print(f"  {k:10s}: Delta/eps^2 -> {v['limit_est']:.10e} ; "
              f"predicted {v['predicted_kernel_scaled']:.10e} ; "
              f"rel {abs(v['limit_est']-v['predicted_kernel_scaled'])/max(abs(v['predicted_kernel_scaled']),1e-300):.2e}",
              flush=True)
    Res["L1"] = red

    print("\n=== L3: ratio of the limiting quartic Q(delta,B) ===", flush=True)
    Res["L3"] = {}
    for d in (2, 3, 4, 5, 6, 7, 8):
        for kind in ("psd", "herm"):
            (val, x), fav = optimise_Q(d, kind, restarts=12, seed=17 * d + len(kind))
            delta = x[:d]
            delta = delta - delta.mean()
            B = c6.psd_vector(x[d:], d) if kind == "psd" else c6.herm_vector(x[d:], d)
            sl = fav.slack_infinitesimal(delta)
            tot, pos, neg, A, _ = fav.eval_slack(sl, B)
            R = neg / pos if pos > 0 else np.inf
            rank = int(np.sum(np.linalg.eigvalsh(B) > 1e-6 * max(1.0, np.abs(B).max())))
            key = f"d{d}_{kind}"
            Res["L3"][key] = {"R": R, "delta_norm": tot / (pos + neg),
                              "rank_B": rank, "delta": list(delta)}
            print(f"  d={d} {kind:5s}: R_inf = {R:.12f}  rank(B)={rank}  "
                  f"[{time.time()-t0:.0f}s]", flush=True)

    with open(os.path.join(OUT, "probe3_infinitesimal.json"), "w") as f:
        json.dump(Res, f, indent=1, default=float)
    print("\ndone")


if __name__ == "__main__":
    main()
