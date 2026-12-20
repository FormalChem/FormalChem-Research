"""Phase 6E probe 6 - settle whether the small negative weak-majorization /
lambda_max slacks at n=3 (probe5) are genuine violations or float/boundary noise.

For (m=4, n=3, d in {3,4}) we re-optimise the sharpest prefix-sum slack and the
lambda_max slack, CAPTURE the witness, then recompute the slack in mpmath at
dps=60 (rationalising the spectrum/B).  A slack that survives high precision and
whose matrices have moderate dynamic range is a genuine violation.
"""
import sys, json
sys.path.insert(0, ".")
import numpy as np
import mpmath as mp
import common6e as C
from scipy.optimize import minimize

OUT = {}
RNG = np.random.default_rng(424242)
mp.mp.dps = 60


def herm(M):
    return 0.5 * (M + M.conj().T)


def slacks_float(a, B, n, m):
    W = C.wordavg_matrix(a, B, n, m)
    T = C.target_matrix(a, B, n, m)
    lw = np.sort(np.linalg.eigvalsh(herm(W)))[::-1]
    lt = np.sort(np.linalg.eigvalsh(herm(T)))[::-1]
    cw, ct = np.cumsum(lw), np.cumsum(lt)
    return float(np.min(cw - ct)), float(lw[0] - lt[0]), W, T, a, B


def wordavg_matrix_mp(a, B, n, m):
    d = len(a)
    amp = [mp.mpf(float(x)) for x in a]
    Bmp = C.to_mp_matrix(B, 60)
    tot = mp.zeros(d, d)
    cnt = 0
    for c in C.compositions(n, m):
        word = mp.eye(d)
        for r in range(m):
            Dc = mp.diag([amp[i] ** c[r] for i in range(d)])
            word = word * Bmp * Dc
        tot += word
        cnt += 1
    return tot / cnt, Bmp, amp


def target_matrix_mp(amp, Bmp, n, m):
    d = len(amp)
    Anm = mp.diag([amp[i] ** (mp.mpf(n) / m) for i in range(d)])
    M = Anm * Bmp
    R = mp.eye(d)
    for _ in range(m):
        R = R * M
    return R


def eig_slack_mp(a, B, n, m):
    W, Bmp, amp = wordavg_matrix_mp(a, B, n, m)
    T = target_matrix_mp(amp, Bmp, n, m)
    Wh = (W + W.H) / 2
    Th = (T + T.H) / 2
    ew = sorted([mp.re(x) for x in mp.eighe(Wh, eigvals_only=True)], reverse=True)
    et = sorted([mp.re(x) for x in mp.eighe(Th, eigvals_only=True)], reverse=True)
    cw = np.cumsum([float(x) for x in ew])
    ct = np.cumsum([float(x) for x in et])
    return float(np.min(cw - ct)), float(ew[0] - et[0])


def run():
    m = 4
    results = []
    for n in [2, 3]:
        for d in [3, 4]:
            def obj(x):
                la = x[:d]
                a = np.exp(la - la.max())
                B = C.herm_from_vec(x[d:], d)
                nb = np.linalg.norm(B, 'fro')
                if nb < 1e-9:
                    return 1e9
                s, lm, *_ = slacks_float(a, B / nb, n, m)
                return s  # minimise weak-majorisation prefix slack
            best = np.inf; bx = None
            for _ in range(40):
                x0 = RNG.normal(size=d + d * d)
                r = minimize(obj, x0, method="Nelder-Mead",
                             options={"maxiter": 4000, "fatol": 1e-14,
                                      "xatol": 1e-10})
                if r.fun < best:
                    best = r.fun; bx = r.x
            la = bx[:d]; a = np.exp(la - la.max())
            B = C.herm_from_vec(bx[d:], d); B = B / np.linalg.norm(B, 'fro')
            sfl, lmfl, W, T, _, _ = slacks_float(a, B, n, m)
            dyn = float(np.max(np.abs(W)) / (np.min(np.abs(np.linalg.eigvalsh(herm(W)))) + 1e-300))
            smp, lmmp = eig_slack_mp(a, B, n, m)
            rec = {"n": n, "d": d, "float_M3_slack": sfl, "float_lmax_slack": lmfl,
                   "mp_M3_slack": smp, "mp_lmax_slack": lmmp,
                   "spectrum_ratio": float(a.max() / a.min())}
            results.append(rec)
            print(f"  m4 n={n} d={d}: floatM3={sfl:.3e} mpM3={smp:.3e} "
                  f"floatLmax={lmfl:.3e} mpLmax={lmmp:.3e} "
                  f"specratio={a.max()/a.min():.2e}", flush=True)
    OUT["verify"] = results
    with open("out/probe6_verify_major.json", "w") as f:
        json.dump(OUT, f, indent=2)
    print("wrote out/probe6_verify_major.json", flush=True)


if __name__ == "__main__":
    run()
