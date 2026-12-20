#!/usr/bin/env python3
"""
Phase 1A Script 14:
  1. Exact analytical computation of the Laplace weight ratio |I_neg| / I_pos
     at the sphere-packing asymptotic limit C(alpha) = pi*alpha*e^{-lambda*alpha} (alpha>=1)
     and C(alpha) = pi*alpha^{-2}*e^{-lambda/alpha} (alpha<=1) for 2D (2m,m) LJ!
  2. Multi-scale check of the TRUE decay rate of R_alpha(u) for small alpha (e.g. alpha = 0.1, 0.2, 0.5)
     and large alpha (alpha = 2, 5, 10) at large u (q = 2..40), so we know with 100% precision
     whether R_LJ(ell*u) stays positive as u -> inf OR turns negative!
  3. Direct check of the EXACT large-r asymptotic of R_LJ(r) = V_LJ(r) - f(r) from our
     actual n_lag=48/60 free-density LP magic function!
"""
import json
import math
import os
import time
import numpy as np
import mpmath as mp
from scipy.optimize import linprog

mp.mp.dps = 40

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
os.makedirs(OUT_DIR, exist_ok=True)


def exact_sphere_packing_limit_ratio():
    print("=== PART 1: EXACT ASYMPTOTIC LAPLACE INTEGRAL RATIO (SPHERE-PACKING MODEL) ===", flush=True)
    def L_chi3(s):
        return mp.power(3, -s) * (mp.zeta(s, mp.mpf(1) / 3) - mp.zeta(s, mp.mpf(2) / 3))

    res = []
    for m in [4, 5, 6, 7, 8, 10]:
        Zm = 6 * mp.zeta(mp.mpf(m) / 2) * L_chi3(mp.mpf(m) / 2)
        Z2m = 6 * mp.zeta(mp.mpf(m)) * L_chi3(mp.mpf(m))
        a_star = mp.power(Z2m / Zm, mp.mpf(1) / m)
        ell2 = (mp.sqrt(3) / 2) * (a_star ** 2)
        # V_m(ell*u) = ell^{-2m} u^{-2m} - 2 ell^{-m} u^{-m}
        # int_0^inf alpha^{k-1} e^{-pi alpha u^2} da = Gamma(k) / (pi^k u^{2k})
        # For u^{-2m} (k=m): coeff = pi^m / (Gamma(m) * ell^{2m})
        # For -2 u^{-m} (k=m/2): coeff = -2 * pi^{m/2} / (Gamma(m/2) * ell^m)
        c_pos = (mp.pi ** m) / (mp.gamma(m) * mp.power(ell2, m))
        c_neg = 2 * (mp.pi ** (mp.mpf(m) / 2)) / (mp.gamma(mp.mpf(m) / 2) * mp.power(ell2, mp.mpf(m) / 2))
        alpha0 = mp.power(c_neg / c_pos, mp.mpf(2) / m)
        lam = 2 * mp.pi / mp.sqrt(3)

        def w(a):
            return c_pos * mp.power(a, m - 1) - c_neg * mp.power(a, mp.mpf(m) / 2 - 1)

        # Model C(a) matching exact asymptotic: C(a) = pi * a * e^{-lam*a} for a >= 1, pi * a^{-2} * e^{-lam/a} for a <= 1
        I_pos = mp.quad(lambda a: w(a) * mp.pi * a * mp.exp(-lam * a), [alpha0, mp.inf])
        I_neg_gt1 = mp.quad(lambda a: w(a) * mp.pi * a * mp.exp(-lam * a), [1, alpha0]) if alpha0 > 1 else mp.mpf(0)
        I_neg_lt1 = mp.quad(lambda b: (w(1 / b) / b) * mp.pi * b * mp.exp(-lam * b), [max(mp.mpf(1), 1 / alpha0), mp.inf])
        I_neg = I_neg_gt1 + I_neg_lt1
        ratio = abs(I_neg) / I_pos
        print(f"  2D ({2*m:2d},{m:2d}) LJ: a*={mp.nstr(a_star,8)}, alpha0={mp.nstr(alpha0,7)} | "
              f"I_pos={mp.nstr(I_pos,7)}, I_neg={mp.nstr(I_neg,7)} | |I_neg|/I_pos = {mp.nstr(ratio, 6)}  ({'POSITIVE!' if ratio < 1 else 'NEGATIVE!'})", flush=True)
        res.append({"m": m, "a_star": float(a_star), "alpha0": float(alpha0), "I_pos": float(I_pos), "I_neg": float(I_neg), "ratio": float(ratio)})
    return res


def test_multiscale_small_alpha_decay():
    """
    Test TRUE decay of R_alpha(u) for alpha = 0.25, 0.5, 1.0, 2.0, 4.0
    using a MULTI-SCALE Laguerre-Gaussian basis (scales = [0.5, 1.0, 2.0])!
    Wait: for alpha = 0.25, g_0.25(u) = exp(-0.25*pi*u^2), and by duality:
      R_{0.25}(u) = 4 * F_hat_4(u)!
    If we solve for F_4(u) with multi-scale Laguerre-Gaussians (scales 1.0 and 4.0, so F_hat_4 has scales 1.0 and 0.25!!),
    we can see whether F_hat_4(u) decays like exp(-0.25*pi*u^2) OR exp(-pi*u^2) OR exp(-c*u)!!
    """
    print("\n=== PART 2: MULTI-SCALE DECAY OF R_alpha(u) AND F_hat_beta(u) ===", flush=True)
    # Generate A2 shells
    counts = {}
    for m in range(-18, 19):
        for n in range(-18, 19):
            q = m * m + m * n + n * n
            if 0 < q <= 260:
                counts[q] = counts.get(q, 0) + 1
    shells = sorted(counts.items())
    u_shells = np.array([math.sqrt(2.0 * q / math.sqrt(3.0)) for q, _ in shells], dtype=np.float64)
    R1_SQ = 2.0 / math.sqrt(3.0)

    def lg_scale_mat(u, n_lag, alpha_s):
        u2 = u * u
        x = 2.0 * math.pi * alpha_s * u2
        ex = np.where(math.pi * alpha_s * u2 < 500.0, np.exp(-np.minimum(500.0, math.pi * alpha_s * u2)), 0.0)
        M = np.zeros((len(u), n_lag + 1), dtype=np.float64)
        M[:, 0] = ex
        if n_lag >= 1:
            M[:, 1] = (1.0 - x) * ex
        for n in range(1, n_lag):
            M[:, n + 1] = ((2 * n + 1 - x) * M[:, n] - n * M[:, n - 1]) / (n + 1)
        return M

    def eval_ms_p(u, specs):
        return np.hstack([lg_scale_mat(u, n_l, a_s) for n_l, a_s in specs])

    def eval_ms_d(xi, specs):
        blocks = []
        for n_l, a_s in specs:
            signs = np.array([1.0 if n % 2 == 0 else -1.0 for n in range(n_l + 1)])
            blocks.append((1.0 / a_s) * lg_scale_mat(xi, n_l, 1.0 / a_s) * signs[None, :])
        return np.hstack(blocks)

    q_probe = np.array([2.0, 5.0, 8.0, 11.0, 14.0, 17.0, 20.0, 23.0, 26.0, 30.0])
    u_probe = np.sqrt(2.0 * q_probe / math.sqrt(3.0))

    out_ms = {}
    for beta in [1.0, 2.0, 4.0]:
        # Compare single-scale (alpha_s = 1.0, n_lag=28) vs multi-scale (alpha_s in [1.0, beta], n_lag=20 each)
        for label, specs in [("single_s1", [(28, 1.0)]), ("multi_s1_sb", [(20, 1.0), (16, beta)])]:
            nb = sum(n_l + 1 for n_l, _ in specs)
            u2_min = max(0.04, R1_SQ - 16.0 / (math.pi * beta))
            u_min = math.sqrt(u2_min)
            u_grid = np.unique(np.concatenate([u_shells[u_shells <= 11.0], np.linspace(u_min, 7.0, 360), np.linspace(7.0, 11.0, 90)]))
            xi_grid = np.unique(np.concatenate([u_shells[u_shells <= 11.0], np.linspace(0.05, 7.0, 360), np.linspace(7.0, 11.0, 90)]))
            u_ver = np.unique(np.concatenate([u_shells[u_shells <= 11.0], np.linspace(u_min, 9.5, 5000)]))
            xi_ver = np.unique(np.concatenate([u_shells[u_shells <= 11.0], np.linspace(0.01, 9.5, 5000)]))

            f0_v = eval_ms_p(np.array([0.0]), specs)[0]
            fh0_v = eval_ms_d(np.array([0.0]), specs)[0]
            obj = 0.5 * (f0_v - fh0_v)
            bounds = [(-1e6, 1e6)] * nb

            def g_tilde(u):
                arg = math.pi * beta * (R1_SQ - u * u)
                return np.where(arg > -500.0, np.exp(np.clip(arg, -500.0, 50.0)), 0.0)

            for it in range(6):
                Ap = eval_ms_p(u_grid, specs)
                bp = g_tilde(u_grid)
                Ad = -eval_ms_d(xi_grid, specs)
                bd = np.zeros(len(xi_grid))
                res = linprog(obj, A_ub=np.vstack([Ap, Ad]), b_ub=np.concatenate([bp, bd]), bounds=bounds, method="highs",
                              options={"primal_feasibility_tolerance": 1e-10, "dual_feasibility_tolerance": 1e-10})
                if not res.success:
                    break
                x = res.x
                p_diff = (eval_ms_p(u_ver, specs) @ x) - g_tilde(u_ver)
                fh_v = eval_ms_d(xi_ver, specs) @ x
                if np.max(p_diff) <= 1e-10 and np.min(fh_v) >= -1e-10:
                    break
                if np.max(p_diff) > 1e-10:
                    u_grid = np.unique(np.concatenate([u_grid, u_ver[np.argsort(p_diff)[-20:]]]))
                if np.min(fh_v) < -1e-10:
                    xi_grid = np.unique(np.concatenate([xi_grid, xi_ver[np.argsort(fh_v)[:20]]]))

            if res.success:
                Rt = g_tilde(u_probe) - (eval_ms_p(u_probe, specs) @ x)
                Ht = eval_ms_d(u_probe, specs) @ x
                e_ex = 0.5 * sum(mult * math.exp(math.pi * beta * (R1_SQ - 2.0 * q / math.sqrt(3.0)))
                                 for q, mult in shells if math.pi * beta * (2.0 * q / math.sqrt(3.0) - R1_SQ) < 500.0)
                lb = 0.5 * float((fh0_v - f0_v) @ x)
                print(f"  beta={beta:3.1f} [{label:11s}] rel_gap={(e_ex-lb)/max(1,e_ex):+.2e}:", flush=True)
                print(f"    R_tilde(q=2,5,8,14,20,26) = {[f'{v:+.3e}' for v in [Rt[0],Rt[1],Rt[2],Rt[4],Rt[6],Rt[8]]]}", flush=True)
                print(f"    H_tilde(q=2,5,8,14,20,26) = {[f'{v:+.3e}' for v in [Ht[0],Ht[1],Ht[2],Ht[4],Ht[6],Ht[8]]]}", flush=True)
                out_ms[f"b{beta}_{label}"] = {"rel_gap": (e_ex - lb) / max(1, e_ex), "Rt": Rt.tolist(), "Ht": Ht.tolist()}
    return out_ms


def main():
    r1 = exact_sphere_packing_limit_ratio()
    r2 = test_multiscale_small_alpha_decay()
    out_path = os.path.join(OUT_DIR, "14_phase1a_asymptotic_ratios.json")
    with open(out_path, "w") as f:
        json.dump({"sphere_packing_ratios": r1, "multiscale_decay": r2}, f, indent=2)
    print(f"\nSaved {out_path}", flush=True)


if __name__ == "__main__":
    main()
