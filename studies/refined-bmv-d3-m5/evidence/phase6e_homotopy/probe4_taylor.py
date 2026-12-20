"""Phase 6E probe 4 - Mechanism 2: higher-order Taylor coefficients of the
homotopy defect  Delta_inf(sH,B) = sum_{k>=2} c_k(H,B) s^k.

c_0 = c_1 = 0 (proved: both averages share first t-derivative Tr(H B^m)).
c_2 >= 0 (= positive multiple of Q_m, proved in probe1).
Question: are c_4 >= 0 and c_6 >= 0 for traceless H (even m)?  (If not -> a
term-by-term-in-s Taylor positivity proof is impossible.)

Coefficients extracted by a double Cauchy contour:
  wordAvg_inf(sH,B) = m! [t^m] Tr e^{sH+tB};  c_k = [s^k](wordAvg_inf - bary).
Cross-checked against mpmath.taylor of the Opitz divided-difference defect.
"""
import sys, json, math
sys.path.insert(0, ".")
import numpy as np
from scipy.linalg import expm
import common6e as C

OUT = {}
RNG = np.random.default_rng(90210)


def _wa_inf_cplx(H, B, m, rho_t=0.12, Nt=32):
    th = 2 * np.pi * np.arange(Nt) / Nt
    z = rho_t * np.exp(1j * th)
    acc = 0j
    for q in range(Nt):
        acc += np.trace(expm(H + z[q] * B)) * np.exp(-1j * m * th[q])
    return math.factorial(m) * rho_t ** (-m) * acc / Nt


def _bary_cplx(H, B, m):
    E = expm(H / m)
    return np.trace(np.linalg.matrix_power(E @ B, m))


def dinf_taylor(H, B, m, K, rho_s=0.3, Ns=28, rho_t=0.12, Nt=22):
    """Return real Taylor coeffs c_0..c_K of Delta_inf(sH,B) in s."""
    al = 2 * np.pi * np.arange(Ns) / Ns
    sv = rho_s * np.exp(1j * al)
    G = np.empty(Ns, dtype=complex)
    for p in range(Ns):
        Hs = sv[p] * H
        G[p] = _wa_inf_cplx(Hs, B, m, rho_t, Nt) - _bary_cplx(Hs, B, m)
    cs = []
    for k in range(K + 1):
        ck = rho_s ** (-k) * np.mean(G * np.exp(-1j * k * al))
        cs.append(ck.real)
    return np.array(cs)


def crosscheck():
    import mpmath as mp
    hv = np.array([1.0, -0.4, -0.6]); hv = hv - hv.mean()
    Bf = C.herm_from_vec(RNG.normal(size=9), 3)
    Bmp = C.to_mp_matrix(Bf, 50)
    m = 4
    cf = dinf_taylor(np.diag(hv), Bf, m, 6)
    g = lambda s: C.delta_inf(hv, Bmp, m, s=s)
    cm = mp.taylor(g, 0, 6)
    errs = [abs(cf[k] - float(cm[k])) for k in range(2, 7)]
    OUT["crosscheck_taylor_maxabs_err"] = float(max(errs))
    OUT["crosscheck_c"] = {f"c{k}": [float(cf[k]), float(cm[k])] for k in range(7)}
    print("taylor crosscheck c2..c6 maxabs err:", max(errs), flush=True)
    print("  float c:", [f"{v:.4g}" for v in cf], flush=True)


def adversarial_ck(m, which_k, d=3, restarts=25):
    """Minimise c_{which_k}(H,B) over traceless H, Hermitian B (normalised)."""
    from scipy.optimize import minimize

    def obj(x):
        h = x[:d]; h = h - h.mean()
        nh = np.linalg.norm(h)
        B = C.herm_from_vec(x[d:], d)
        nb = np.linalg.norm(B, 'fro')
        if nh < 1e-6 or nb < 1e-6:
            return 1e9
        H = np.diag(h / nh)
        B = B / nb
        cs = dinf_taylor(H, B, m, which_k, Ns=24, Nt=20)
        return cs[which_k]
    best = np.inf; bx = None
    for _ in range(restarts):
        x0 = RNG.normal(size=d + d * d)
        r = minimize(obj, x0, method="Nelder-Mead",
                     options={"maxiter": 700, "fatol": 1e-11, "xatol": 1e-6})
        if r.fun < best:
            best = r.fun; bx = r.x
    return float(best), bx


def run():
    crosscheck()
    res = []
    for m in [4, 6]:
        for k in [4, 6]:
            best, bx = adversarial_ck(m, k, d=3, restarts=10)
            res.append({"m": m, "k": k, "min_ck_normalised": best})
            print(f"  adversarial min c_{k} (m={m}): {best:.4e}", flush=True)
    OUT["adversarial_ck"] = res
    # verdict
    neg = [r for r in res if r["k"] >= 4 and r["min_ck_normalised"] < -1e-6]
    OUT["c4_or_c6_can_be_negative"] = bool(neg)
    OUT["negative_entries"] = neg
    with open("out/probe4_taylor.json", "w") as f:
        json.dump(OUT, f, indent=2)
    print("c4/c6 can go negative:", bool(neg), flush=True)
    print("wrote out/probe4_taylor.json", flush=True)


if __name__ == "__main__":
    run()
