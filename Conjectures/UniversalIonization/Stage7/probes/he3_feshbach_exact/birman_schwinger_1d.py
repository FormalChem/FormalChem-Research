"""Outer-electron positivity for the k=2 Feshbach sector of He-minus.

After projecting the two inner electrons onto the neutral-He ground state Phi_He,
the third electron at radius r (s-wave, u = r*psi) feels, for r > R1, an effective
radial operator bounded below by the induced-dipole polarization well

    A = -1/2 d^2/dr^2 - alpha/(2 r^4)      on (R1, inf),  Dirichlet u(R1)=0.

(The direct monopole term vanishes identically outside the He charge cloud; see
monopole_tail.py. alpha is the static dipole polarizability of neutral He.)

We ask: for which R1 is A >= 0 (no negative/zero bound state)?

Rigorous Hardy bound: in 3D, -1/2 Delta >= 1/(8 r^2), so
    A >= 1/(8 r^2) - alpha/(2 r^4) >= 0   iff   r^2 >= 4 alpha   iff   r >= 2 sqrt(alpha).
This script confirms that threshold is NOT sharp for the Dirichlet-cut problem and
computes the true universal critical point.

Scaling r = sqrt(alpha) s maps A to (1/alpha)[ -1/2 u_ss - (1/2) u/s^4 ] on (R1/sqrt(alpha), inf),
so the sign of inf spec(A) depends only on c := R1/sqrt(alpha).  Hence R1_crit = c* sqrt(alpha)
with c* a single universal constant (<= 2 by Hardy).  We find c* numerically.

Pure CPU, numpy only.
"""
import json
import numpy as np
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def _tridiag(R1, alpha, L, n):
    """Symmetric tridiagonal of -1/2 u'' - (alpha/2)/r^4 on uniform grid (R1,L), Dirichlet ends."""
    h = (L - R1) / (n + 1)
    r = R1 + h * np.arange(1, n + 1)
    diag = 1.0 / h**2 - 0.5 * alpha / r**4      # -1/2 * (-2/h^2) + V
    off = np.full(n - 1, -0.5 / h**2)           # -1/2 * (1/h^2)
    return diag, off


def count_below(diag, off, sigma):
    """Sturm sequence: number of eigenvalues strictly below sigma (symmetric tridiagonal)."""
    neg = 0
    q = diag[0] - sigma
    if q < 0:
        neg += 1
    tiny = 1e-300
    for i in range(1, len(diag)):
        if q == 0.0:
            q = tiny
        q = (diag[i] - sigma) - off[i - 1] ** 2 / q
        if q < 0:
            neg += 1
    return neg


def lowest_eigenvalue(R1, alpha, L=None, n=8000):
    if L is None:
        L = R1 + 80.0 * np.sqrt(max(alpha, 1.0))
    diag, off = _tridiag(R1, alpha, L, n)
    # Bisection on sigma for the smallest eigenvalue (count_below crosses 0->1).
    lo = float(np.min(diag) - 2.0 * np.max(np.abs(off)) - 1.0)
    hi = float(np.max(diag) + 2.0 * np.max(np.abs(off)) + 1.0)
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if count_below(diag, off, mid) >= 1:
            hi = mid
        else:
            lo = mid
        if hi - lo < 1e-12:
            break
    return 0.5 * (lo + hi)


def has_negative(R1, alpha, L=None, n=8000):
    """True iff the operator has an eigenvalue < 0 (a bound/zero mode). Exact sign test."""
    if L is None:
        L = R1 + 80.0 * np.sqrt(max(alpha, 1.0))
    diag, off = _tridiag(R1, alpha, L, n)
    return count_below(diag, off, 0.0) >= 1


def critical_c(alpha=1.0, tol=1e-5):
    """Bisect on c = R1/sqrt(alpha) for the zero crossing of inf spec, at fixed alpha."""
    sa = np.sqrt(alpha)
    f = lambda c: has_negative(c * sa, alpha)
    lo, hi = 0.05, 1.5
    assert f(lo) and not f(hi)
    while hi - lo > tol:
        mid = 0.5 * (lo + hi)
        if f(mid):
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def main():
    out = {"operator": "-1/2 u'' - (alpha/2) u / r^4 on (R1, inf), Dirichlet u(R1)=0",
           "hardy_threshold_c": 2.0,
           "hardy_statement": "A >= 1/(8r^2) - alpha/(2r^4) >= 0 for r >= 2*sqrt(alpha)"}

    # (1) Universal scaling check: critical c should be alpha-independent.
    c_by_alpha = {}
    for alpha in [0.5, 1.0, 1.383192, 2.0, 4.0]:
        c_by_alpha[alpha] = critical_c(alpha)
    out["critical_c_vs_alpha"] = c_by_alpha
    # Grid-convergence check on the critical c (alpha=1) at several resolutions.
    conv = {}
    for nn in [4000, 8000, 16000, 32000]:
        sa = 1.0
        lo, hi = 0.05, 1.5
        f = lambda c: has_negative(c * sa, 1.0, n=nn)
        while hi - lo > 1e-4:
            mid = 0.5 * (lo + hi)
            if f(mid):
                lo = mid
            else:
                hi = mid
        conv[nn] = 0.5 * (lo + hi)
    out["critical_c_grid_convergence_alpha1"] = conv
    c_star = np.mean(list(c_by_alpha.values()))
    out["critical_c_star"] = c_star
    out["critical_c_star_spread"] = max(c_by_alpha.values()) - min(c_by_alpha.values())

    # (2) The He number: alpha(He) ~ 1.383192 a0^3 (exact reference).
    alpha_he = 1.383192
    out["alpha_He_reference"] = alpha_he
    out["R1_crit_He_true"] = c_star * np.sqrt(alpha_he)
    out["R1_crit_He_hardy"] = 2.0 * np.sqrt(alpha_he)

    # (3) Positivity margin at candidate Dirichlet radii: lowest eigenvalue must be > 0.
    margins = []
    for R1 in [2.0, 2.352, 2.5, 3.0, 3.5, 4.0, 5.0]:
        lam = lowest_eigenvalue(R1, alpha_he)
        margins.append({"R1": R1, "lowest_eigenvalue": lam,
                        "positive": bool(lam > 0),
                        "hardy_floor_at_R1": 1.0 / (8 * R1**2) - 0.5 * alpha_he / R1**4})
    out["He_positivity_scan"] = margins

    (ROOT / "birman_schwinger_1d.json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
