"""Phase 6E probe 5 - Mechanism 3 (eigenvalue weak-majorization / lambda_max /
antisymmetric-tensor lift) and Mechanism 4 (singular-value weak log-majorization
a la Araki; pinching).

Let  W = wordavg_matrix(n,m,A,B)  and  T = (A^{n/m} B)^m.
The trace inequality (E_{n,m}) is  Re Tr W >= Re Tr T, i.e. Tr Herm(W) >= Tr Herm(T).

Strengthenings tested (adversarial min of the sharpest-prefix slack):
  (M3)  lambda(Herm W) weakly majorises lambda(Herm T):
        for all k, sum_{i<=k} lam_i^down(Herm W) >= sum_{i<=k} lam_i^down(Herm T)
        -> Ky Fan / Lambda^k lift. k=1 is the lambda_max inequality.
  (M4a) singular values weak log-majorisation:
        for all k, prod_{i<=k} sigma_i(T) <= prod_{i<=k} sigma_i(W)   (Araki engine)
  (M4b) pinching in B-eigenbasis: Tr(P_B(A) B^m) vs Tr(A B^m) (diagnostic).
A clearly-negative sharpest slack => that strengthening FAILS (no lift).
"""
import sys, json
sys.path.insert(0, ".")
import numpy as np
from scipy.linalg import fractional_matrix_power
import common6e as C

OUT = {}
RNG = np.random.default_rng(1618)


def herm(M):
    return 0.5 * (M + M.conj().T)


def prefix_sum_slack(wmat, tmat):
    """min_k [ sum_{i<=k} lam^down(Herm wmat) - sum_{i<=k} lam^down(Herm tmat) ]."""
    lw = np.sort(np.linalg.eigvalsh(herm(wmat)))[::-1]
    lt = np.sort(np.linalg.eigvalsh(herm(tmat)))[::-1]
    cw = np.cumsum(lw); ct = np.cumsum(lt)
    return float(np.min(cw - ct)), float(lw[0] - lt[0])


def prefix_logprod_slack(wmat, tmat):
    """min_k [ sum_{i<=k} log sigma_i(W) - log sigma_i(T) ] (weak log-major)."""
    sw = np.sort(np.linalg.svd(wmat, compute_uv=False))[::-1]
    st = np.sort(np.linalg.svd(tmat, compute_uv=False))[::-1]
    lw = np.cumsum(np.log(sw + 1e-300))
    lt = np.cumsum(np.log(st + 1e-300))
    return float(np.min(lw - lt))


def matrices(a, B, n, m):
    W = C.wordavg_matrix(a, B, n, m)
    T = C.target_matrix(a, B, n, m)
    return W, T


def adversarial(n, m, d, mode, metric, restarts=20):
    from scipy.optimize import minimize

    def obj(x):
        la = x[:d]
        a = np.exp(la - la.max())           # PSD spectrum, scale-normalised
        if mode == "psd":
            B = C.psd_from_vec(x[d:], d)
        else:
            B = C.herm_from_vec(x[d:], d)
        nb = np.linalg.norm(B, 'fro')
        if nb < 1e-9:
            return 1e9
        B = B / nb
        W, T = matrices(a, B, n, m)
        if metric == "M3":
            s, _ = prefix_sum_slack(W, T)
        elif metric == "lmax":
            _, s = prefix_sum_slack(W, T)
        else:  # M4a
            s = prefix_logprod_slack(W, T)
        return s
    best = np.inf; bx = None
    for _ in range(restarts):
        x0 = RNG.normal(size=d + d * d)
        r = minimize(obj, x0, method="Nelder-Mead",
                     options={"maxiter": 2500, "fatol": 1e-12, "xatol": 1e-8})
        if r.fun < best:
            best = r.fun; bx = r.x
    return float(best)


def run_m3_m4():
    res = []
    for m in [3, 4]:
        for n in [1, 2, 3]:
            for d in [3, 4]:
                mode = "herm" if m % 2 == 0 else "psd"
                for metric in ["M3", "lmax", "M4a"]:
                    s = adversarial(n, m, d, mode, metric, restarts=14)
                    res.append({"m": m, "n": n, "d": d, "mode": mode,
                                "metric": metric, "sharpest_slack": s})
                    print(f"  m={m} n={n} d={d} {metric}: sharpest slack = {s:.3e}",
                          flush=True)
    OUT["m3_m4"] = res


def run_pinching():
    """M4b: compare Tr(A B^m) to Tr(pinch_B(A) B^m); also to Tr((A^{1/m}B)^m)."""
    recs = []
    for _ in range(200):
        d = int(RNG.integers(3, 6))
        m = int(RNG.choice([3, 4]))
        la = RNG.normal(size=d)
        a = np.exp(la - la.max())
        A = np.diag(a)
        Br = RNG.normal(size=(d, d)) + 1j * RNG.normal(size=(d, d))
        B = Br + Br.conj().T
        w, U = np.linalg.eigh(B)
        # pinch A onto B-eigenbasis (keep only diagonal in that basis)
        Ab = U.conj().T @ A @ U
        Apinch = U @ np.diag(np.diag(Ab)) @ U.conj().T
        full = np.trace(A @ np.linalg.matrix_power(B, m)).real
        pin = np.trace(Apinch @ np.linalg.matrix_power(B, m)).real
        recs.append(full - pin)
    recs = np.array(recs)
    OUT["pinching_TrABm_minus_pinched"] = {
        "min": float(recs.min()), "max": float(recs.max()),
        "frac_full_ge_pinch": float(np.mean(recs >= -1e-9))}
    print("pinching Tr(A B^m) - Tr(pinch B^m): min=%.3e max=%.3e frac>=0=%.3f"
          % (recs.min(), recs.max(), np.mean(recs >= -1e-9)), flush=True)


if __name__ == "__main__":
    run_m3_m4()
    run_pinching()
    with open("out/probe5_majorization.json", "w") as f:
        json.dump(OUT, f, indent=2)
    print("wrote out/probe5_majorization.json", flush=True)
