"""Phase 6E probe 3 - Mechanism 1: spectral-scaling homotopy s->sH and the
discrete n-monotonicity (inductive step).

Continuous "infinity" word-average computed in float via a Cauchy contour
  wordAvg_inf(sH,B) = d^m/dt^m |_0 Tr e^{sH+tB}
                    = m! rho^{-m} mean_j Tr e^{sH + rho e^{i th_j} B} e^{-i m th_j}
cross-checked against the mpmath Opitz divided-difference evaluator.

Tests (PASS = universal => candidate proof engine; FAIL = counterexample):
  (M1a) rho_m(s) = wordAvg_inf(sH,B)/barycenter(sH,B) monotone non-decreasing, s>0
  (M1b) f(s) = Delta_inf(sH,B) non-decreasing when Tr H = 0
  (M1c) d/ds log wordAvg_inf >= d/ds log barycenter
  (M1d) n |-> wordAvg(n,m,A,B)/target(n,m,A,B) monotone non-decreasing in n
"""
import sys, json, math
sys.path.insert(0, ".")
import numpy as np
from scipy.linalg import expm
import common6e as C

OUT = {}
RNG = np.random.default_rng(31337)


def wa_inf_float(H, B, m, rho=0.12, N=64):
    """m-th t-derivative of Tr e^{H+tB} at 0 (= continuous simplex average)."""
    th = 2 * np.pi * np.arange(N) / N
    z = rho * np.exp(1j * th)
    acc = 0j
    for j in range(N):
        acc += np.trace(expm(H + z[j] * B)) * np.exp(-1j * m * th[j])
    return (math.factorial(m) * rho ** (-m) * acc / N)


def bary_float(H, B, m):
    E = expm(H / m)
    M = E @ B
    return np.trace(np.linalg.matrix_power(M, m))


def rho_f(H, B, m, s):
    wa = wa_inf_float(s * H, B, m).real
    bc = bary_float(s * H, B, m).real
    return wa, bc


def crosscheck_mp():
    """Validate wa_inf_float against mpmath divided-difference at a few points."""
    import mpmath as mp
    hv = np.array([0.4, -0.9, 1.3])
    Bf = C.herm_from_vec(RNG.normal(size=9), 3)
    Bmp = C.to_mp_matrix(Bf, 40)
    errs = []
    for m in [2, 3, 4]:
        for s in [0.3, 1.0]:
            H = s * np.diag(hv)
            fv = wa_inf_float(H, Bf, m).real
            mv = float(mp.re(C.wordavg_inf(hv, Bmp, m, s=s)))
            errs.append(abs(fv - mv) / (abs(mv) + 1e-12))
    OUT["crosscheck_float_vs_mpmath_maxrelerr"] = float(max(errs))
    print("crosscheck float vs mpmath max rel err:", max(errs), flush=True)


def homotopy_on(H, B, m, label, smax=2.0, ns=21):
    """Tabulate rho(s), f(s); report monotonicity on (0, smax]."""
    Ht = H - np.trace(H) / H.shape[0] * np.eye(H.shape[0])  # traceless version
    svals = np.linspace(smax / ns, smax, ns)
    rhos, fs, lg_wa, lg_bc = [], [], [], []
    for s in svals:
        wa, bc = rho_f(H, B, m, s)
        rhos.append(wa / bc if bc > 0 else np.nan)
        waf, _ = rho_f(Ht, B, m, s)
        bcf = bary_float(s * Ht, B, m).real
        fs.append(waf - bcf)
        lg_wa.append(wa); lg_bc.append(bc)
    rhos = np.array(rhos); fs = np.array(fs)
    drho = np.diff(rhos)
    df = np.diff(fs)
    # log-derivative comparison via finite diff on original H
    lg_wa = np.array(lg_wa); lg_bc = np.array(lg_bc)
    dlwa = np.diff(np.log(np.abs(lg_wa)))
    dlbc = np.diff(np.log(np.abs(lg_bc)))
    rec = {
        "label": label, "m": m,
        "rho_monotone": bool(np.all(drho >= -1e-9 * (np.abs(rhos[:-1]) + 1))),
        "rho_min_fwd_diff": float(np.nanmin(drho)),
        "rho_min": float(np.nanmin(rhos)), "rho_at_smax": float(rhos[-1]),
        "f_monotone_tracelessH": bool(np.all(df >= -1e-9 * (np.abs(fs[:-1]) + 1))),
        "f_min_fwd_diff": float(np.min(df)), "f_min": float(np.min(fs)),
        "logderiv_wa_ge_bc": bool(np.all(dlwa - dlbc >= -1e-9)),
        "logderiv_min_gap": float(np.min(dlwa - dlbc)),
    }
    return rec


def discrete_n_monotone(a, B, m, N):
    """ratio_n = wordAvg(n,m)/target(n,m); check monotone non-decreasing."""
    ratios = []
    for n in range(1, N + 1):
        wa = C.wordavg_scalar(a, B, n, m)
        tg = C.target_scalar(a, B, n, m)
        ratios.append(wa / tg if tg > 1e-300 else np.nan)
    ratios = np.array(ratios)
    dr = np.diff(ratios)
    return ratios, dr


def find_near_critical(m, d, mode, restarts=12):
    """Quick adversarial min of Delta_inf(H,B) (traceless H) -> near-critical witness."""
    from scipy.optimize import minimize

    def obj(x):
        h = x[:d]; h = h - h.mean()
        if mode == "psd":
            B = C.psd_from_vec(x[d:], d)
        else:
            B = C.herm_from_vec(x[d:], d)
        nb = np.linalg.norm(B, 'fro')
        if nb < 1e-9:
            return 1.0
        B = B / nb
        H = np.diag(h)
        wa = wa_inf_float(H, B, m).real
        bc = bary_float(H, B, m).real
        return (wa - bc) / (abs(bc) + 1e-12)
    best = np.inf; bx = None
    for _ in range(restarts):
        x0 = RNG.normal(size=d + d * d)
        r = minimize(obj, x0, method="Nelder-Mead",
                     options={"maxiter": 800, "fatol": 1e-10, "xatol": 1e-6})
        if r.fun < best:
            best = r.fun; bx = r.x
    h = bx[:d]; h = h - h.mean()
    B = (C.psd_from_vec(bx[d:], d) if mode == "psd" else C.herm_from_vec(bx[d:], d))
    B = B / np.linalg.norm(B, 'fro')
    return np.diag(h), B, float(best)


def run_structured():
    recs = []
    # N1 witness H = diag(-12,0,0,0,12), random B both psd & herm
    HN1 = np.diag([-12.0, 0.0, 0.0, 0.0, 12.0])
    for mode in ["psd", "herm"]:
        B = (C.psd_from_vec(RNG.normal(size=25), 5) if mode == "psd"
             else C.herm_from_vec(RNG.normal(size=25), 5))
        B = B / np.linalg.norm(B, 'fro')
        for m in [4, 6]:
            recs.append(homotopy_on(HN1, B, m, f"N1-d5-{mode}"))
    # near-critical witnesses per (m,d,mode)
    for m in [3, 4, 5, 6]:
        for d in [3, 4]:
            mode = "herm" if m % 2 == 0 else "psd"
            H, B, best = find_near_critical(m, d, mode, restarts=4)
            rec = homotopy_on(H, B, m, f"nearcrit-m{m}-d{d}-{mode}")
            rec["witness_min_defect"] = best
            recs.append(rec)
    OUT["M1_homotopy"] = recs
    for r in recs:
        print(f"  [{r['label']} m{r['m']}] rho_mono={r['rho_monotone']} "
              f"f_mono={r['f_monotone_tracelessH']} "
              f"logderiv={r['logderiv_wa_ge_bc']} "
              f"rho_min_ddiff={r['rho_min_fwd_diff']:.2e} "
              f"f_min={r['f_min']:.2e}", flush=True)


def run_discrete():
    recs = []
    cases = []
    # N1 spectrum a = e^{+-12} normalised to max 1 (homogeneous), d=5
    aN1 = np.exp(np.array([-24.0, -12.0, 0.0, -12.0, 0.0]))  # various
    cases.append(("N1geom", np.array([1.0, np.exp(-12), np.exp(-24),
                                      np.exp(-6), np.exp(-18)]), 5))
    rng = np.random.default_rng(55)
    for _ in range(6):
        d = int(rng.integers(3, 6))
        a = np.sort(np.exp(rng.normal(scale=2.0, size=d)))
        cases.append(("randspec", a, d))
    worst = {"min_fwd_diff": np.inf, "where": None}
    for m in [3, 4, 5, 6]:
        for name, a, d in cases:
            mode = "herm" if m % 2 == 0 else "psd"
            B = (C.psd_from_vec(rng.normal(size=d * d), d) if mode == "psd"
                 else C.herm_from_vec(rng.normal(size=d * d), d))
            N = 12
            ratios, dr = discrete_n_monotone(a / a.max(), B, m, N)
            mind = float(np.nanmin(dr))
            mono = bool(np.all(dr >= -1e-9 * (np.abs(ratios[:-1]) + 1)))
            recs.append({"m": m, "spec": name, "d": d, "ratio_monotone": mono,
                         "min_fwd_diff": mind, "ratio_n1": float(ratios[0]),
                         "ratio_nN": float(ratios[-1])})
            if mind < worst["min_fwd_diff"]:
                worst = {"min_fwd_diff": mind, "where": (m, name, d)}
    OUT["M1d_discrete"] = recs
    OUT["M1d_worst"] = worst
    nbad = sum(1 for r in recs if not r["ratio_monotone"])
    print(f"  discrete n-monotone: {len(recs)-nbad}/{len(recs)} monotone; "
          f"worst fwd diff {worst['min_fwd_diff']:.3e} at {worst['where']}",
          flush=True)


def run_adversarial_homotopy():
    """Seek a universal violation of rho monotonicity / f monotonicity."""
    from scipy.optimize import minimize
    out = {}
    for m in [4]:
        d = 3
        svals = np.linspace(0.3, 2.0, 7)

        def neg_min_drho(x):
            h = x[:d]; h = h - h.mean()
            B = C.herm_from_vec(x[d:], d)
            nb = np.linalg.norm(B, 'fro')
            if nb < 1e-9:
                return 1.0
            B = B / nb; H = np.diag(h)
            r = []
            for s in svals:
                wa, bc = rho_f(H, B, m, s)
                r.append(wa / bc if bc > 0 else np.nan)
            r = np.array(r)
            if np.any(np.isnan(r)):
                return 1.0
            return float(np.min(np.diff(r)))   # want to push negative
        best = np.inf
        for _ in range(5):
            x0 = RNG.normal(size=d + d * d)
            res = minimize(neg_min_drho, x0, method="Nelder-Mead",
                           options={"maxiter": 500, "fatol": 1e-11,
                                    "xatol": 1e-6})
            best = min(best, res.fun)
        out[f"m{m}"] = {"min_rho_fwd_diff_found": float(best)}
        print(f"  adversarial rho-mono m={m}: sharpest fwd diff = {best:.3e}",
              flush=True)
    OUT["M1_adversarial"] = out


if __name__ == "__main__":
    crosscheck_mp()
    run_structured()
    run_discrete()
    run_adversarial_homotopy()
    with open("out/probe3_homotopy.json", "w") as f:
        json.dump(OUT, f, indent=2)
    print("wrote out/probe3_homotopy.json", flush=True)
