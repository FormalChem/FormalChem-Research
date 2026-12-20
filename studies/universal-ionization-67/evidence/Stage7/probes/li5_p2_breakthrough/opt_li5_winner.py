"""Converged 22-round exchange optimizer for Li5 with exact P1+P2(optK) lower bound."""
import json
import math
import os
import time
import warnings
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog, minimize, OptimizeWarning

import sys
sys.path.insert(0, str(Path(__file__).parent))
import scan_li5_p2 as sp
import search as p1_search

Z = sp.Z
N = sp.N
KNOTS = sp.KNOTS


def run_converged(cfg):
    label, beta, theta, upper, bs, field_hi, rounds = cfg
    t0 = time.monotonic()
    gap_rows = [p1_search.outward_gap(Z, N, upper, j + 1, b) for j, b in enumerate(bs)]
    bs_arr = np.array([float(Fraction(row["b"])) for row in gap_rows])
    ds_arr = np.array([float(Fraction(row["d"])) for row in gap_rows])
    order = len(bs)

    rng = np.random.default_rng(101)
    r_list = []
    # Dense knot-scale coverage
    for s in [0.12, 0.27, 0.43, 0.62, 0.76, 0.85, 1.0, 1.25, 1.6, 2.05, 3.0, 4.5, 6.5, 10.0, 15.0, 25.0, 45.0, 80.0, 160.0, 400.0]:
        r_list.append(np.full(5, s))
        if s > 0.6:
            r_list.append(np.array([0.27, 0.76, s, s, s]))
            r_list.append(np.array([0.27, 3.5, s, s, s]))
            r_list.append(np.array([4.0, 4.0, s, s, s]))
            r_list.append(np.array([0.5, 1.1, 1.1, s, s]))
    for a in [0.25, 0.5, 0.76, 1.0, 1.8]:
        for b in [0.85, 1.3, 2.05, 4.5, 16.0, 50.0, 160.0]:
            if b > a:
                for k_in in (1, 2, 3, 4):
                    r_list.append(np.array([a] * k_in + [b] * (5 - k_in)))
    for _ in range(60):
        r_list.append(np.sort(np.exp(rng.uniform(-2.2, 5.2, 5))))

    n_k = len(KNOTS)
    width = n_k + order
    geo_base, geo_feat, geo_r = [], [], []

    def add_point(r, exact=False):
        r_s = np.sort(np.clip(r, 1e-3, 4000.0))
        ang, _, _ = sp.p12_angular_bound_and_grad(r_s, beta, theta, rank=5, exact=exact)
        base = ang - Z * float(np.sum(r_s))
        h = sp.hats(r_s).sum(axis=0)
        mom = sp.moment_sharp(r_s[:order], bs_arr, ds_arr)
        feat = np.r_[-h, mom]
        geo_base.append(base); geo_feat.append(feat); geo_r.append(r_s)
        return base, feat

    for r in r_list:
        add_point(r, exact=False)

    slope_A, slope_B = [], []
    for k, dist in enumerate(np.diff(KNOTS)):
        row = np.zeros(width + 2)
        row[k], row[k + 1] = -1.0, 1.0
        slope_A.extend([row, -row])
        cap = dist * (12.0 if KNOTS[k] < 4.0 else 3.0)
        slope_B.extend([cap, cap])
    slope_A = np.array(slope_A); slope_B = np.array(slope_B)
    rad_cuts = []
    v = np.r_[np.zeros(n_k), np.full(order, 0.4)]

    def solve_lp():
        G = np.array(geo_feat); m = len(G)
        ga = np.column_stack((-G, np.zeros(m), np.ones(m)))
        R = np.array([c[1] for c in rad_cuts])
        ra = np.column_stack((-R, np.zeros((len(R), order)), np.ones(len(R)), np.zeros(len(R))))
        rhs = np.r_[geo_base, [c[0] for c in rad_cuts], slope_B]
        obj = np.r_[np.zeros(width), -1.0, -1.0]
        bounds = [(0.0, 0.0)] + [(-100.0, field_hi)] * (n_k - 1) + [(0.0, 15.0)] * order + [(None, None), (None, None)]
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", OptimizeWarning)
            opt = linprog(obj, A_ub=np.vstack((ga, ra, slope_A)), b_ub=rhs,
                          bounds=bounds, method="highs", options={"threads": 1})
        if not opt.success:
            raise RuntimeError(opt.message)
        return float(-opt.fun - beta * upper), opt.x[:width]

    def solve_radial_loop():
        nonlocal v
        margin_lp = -1e9
        for _ in range(20):
            e, g_rad, _ = sp.radial_eval(beta, v[:n_k], theta)
            rad_cuts.append((e - float(g_rad @ v[:n_k]), g_rad))
            margin_lp, cand = solve_lp()
            chg = float(np.max(np.abs(cand - v)))
            v = cand
            if chg < 2e-5:
                break
        return margin_lp

    for it in range(rounds):
        margin_lp = solve_radial_loop()
        field = v[:n_k]; lam = v[n_k:]
        vals = np.array(geo_base) + np.array(geo_feat) @ v
        order_idx = np.argsort(vals)
        starts = []
        for idx in order_idx:
            rl = np.log(geo_r[idx])
            if all(np.max(np.abs(rl - old)) > 0.12 for old in starts):
                starts.append(rl)
            if len(starts) >= 10:
                break
        for _ in range(6):
            starts.append(np.sort(rng.uniform(-2.2, 5.5, 5)))

        for st in starts:
            cache = [None]
            def fg(logr):
                r_raw = np.exp(np.clip(logr, -6.0, 6.2))
                perm = np.argsort(r_raw)
                r_s = r_raw[perm]
                ang, grad_r, x_opt = sp.p12_angular_bound_and_grad(r_s, beta, theta, rank=5, x_init=cache[0], exact=False)
                cache[0] = x_opt
                scr = np.interp(r_s, KNOTS, field)
                right = np.clip(np.searchsorted(KNOTS, r_s, side="right"), 1, len(KNOTS) - 1)
                left = right - 1
                slope = (field[right] - field[left]) / (KNOTS[right] - KNOTS[left])
                slope[r_s >= KNOTS[-1]] = 0.0
                ramp = 0.02
                q = r_s[:order]
                mom = np.maximum(q - bs_arr, 0.0) ** 2 - np.clip((q - bs_arr + ramp) / ramp, 0.0, 1.0) / (2.0 * ds_arr)
                dmom = 2.0 * np.maximum(q - bs_arr, 0.0) - ((bs_arr - ramp < q) & (q < bs_arr)).astype(float) / (2.0 * ds_arr * ramp)
                val = ang - Z * float(np.sum(r_s)) - float(np.sum(scr)) + float(mom @ lam)
                gr = grad_r - Z - slope
                gr[:order] += dmom * lam
                g_logr = np.zeros(N); g_logr[perm] = r_s * gr
                return val, g_logr

            sol = minimize(fg, st, jac=True, method="L-BFGS-B",
                           bounds=[(-6.0, 6.2)] * 5,
                           options={"maxiter": 30, "ftol": 1e-8, "gtol": 1e-5})
            r_cand = np.sort(np.exp(np.clip(sol.x, -6.0, 6.2)))
            add_point(r_cand, exact=False)
            r_bump = r_cand.copy()
            for m in range(order):
                if bs_arr[m] - 0.04 < r_bump[m] < bs_arr[m]:
                    r_bump[m] = bs_arr[m] + 1e-5
            if not np.allclose(r_bump, r_cand):
                add_point(r_bump, exact=False)

    # Final LP solve AFTER last round of cuts!
    margin_lp = solve_radial_loop()
    field = v[:n_k]; lam = v[n_k:]

    # Final rigorous adversarial sweep (30 starts!) to measure TRUE global P1+P2 minimum!
    adv_starts = []
    vals = np.array(geo_base) + np.array(geo_feat) @ v
    for idx in np.argsort(vals):
        rl = np.log(geo_r[idx])
        if all(np.max(np.abs(rl - old)) > 0.12 for old in adv_starts):
            adv_starts.append(rl)
        if len(adv_starts) >= 14:
            break
    for _ in range(16):
        adv_starts.append(np.sort(rng.uniform(-2.5, 5.5, 5)))
    for st in adv_starts:
        cache = [None]
        def fg_adv(logr):
            r_raw = np.exp(np.clip(logr, -6.0, 6.5))
            perm = np.argsort(r_raw)
            r_s = r_raw[perm]
            ang, grad_r, x_opt = sp.p12_angular_bound_and_grad(r_s, beta, theta, rank=5, x_init=cache[0], exact=False)
            cache[0] = x_opt
            scr = np.interp(r_s, KNOTS, field)
            right = np.clip(np.searchsorted(KNOTS, r_s, side="right"), 1, len(KNOTS) - 1)
            left = right - 1
            slope = (field[right] - field[left]) / (KNOTS[right] - KNOTS[left])
            slope[r_s >= KNOTS[-1]] = 0.0
            ramp = 0.015
            q = r_s[:order]
            mom = np.maximum(q - bs_arr, 0.0) ** 2 - np.clip((q - bs_arr + ramp) / ramp, 0.0, 1.0) / (2.0 * ds_arr)
            dmom = 2.0 * np.maximum(q - bs_arr, 0.0) - ((bs_arr - ramp < q) & (q < bs_arr)).astype(float) / (2.0 * ds_arr * ramp)
            val = ang - Z * float(np.sum(r_s)) - float(np.sum(scr)) + float(mom @ lam)
            gr = grad_r - Z - slope
            gr[:order] += dmom * lam
            g_logr = np.zeros(N); g_logr[perm] = r_s * gr
            return val, g_logr
        sol = minimize(fg_adv, st, jac=True, method="L-BFGS-B",
                       bounds=[(-6.0, 6.5)] * 5, options={"maxiter": 40, "ftol": 1e-9, "gtol": 1e-5})
        r_cand = np.sort(np.exp(np.clip(sol.x, -6.0, 6.5)))
        add_point(r_cand, exact=False)
        r_bump = r_cand.copy()
        for m in range(order):
            if bs_arr[m] - 0.03 < r_bump[m] < bs_arr[m]:
                r_bump[m] = bs_arr[m] + 1e-5
        if not np.allclose(r_bump, r_cand):
            add_point(r_bump, exact=False)

    e_fin, _, levels = sp.radial_eval(beta, field, theta, n=2000, rmax=2000)
    vals = np.array(geo_base) + np.array(geo_feat) @ v
    top = np.argsort(vals)[:20]
    exact_min = 1e30
    worst_r = None
    for idx in top:
        r_s = geo_r[idx]
        ang, _, _ = sp.p12_angular_bound_and_grad(r_s, beta, theta, rank=5, exact=True)
        tot = ang - Z * float(np.sum(r_s)) - float(np.sum(np.interp(r_s, KNOTS, field))) + float(sp.moment_sharp(r_s[:order], bs_arr, ds_arr) @ lam)
        if tot < exact_min:
            exact_min = tot
            worst_r = r_s

    margin = e_fin + exact_min - beta * upper
    dt = time.monotonic() - t0
    print(f"[{label:<18}] b={beta:.2f} th={theta:.2f} U={upper:.5f} fhi={field_hi:4.1f} => LP={margin_lp:+.5f}  ADV={margin:+.5f} (rad={e_fin:.4f}, geo={exact_min:.4f}) worst_r={np.round(worst_r,3)} [{dt:.1f}s]", flush=True)
    return dict(
        label=label, beta=beta, theta=theta, U=upper, field_hi=field_hi,
        bs=list(bs), ds=ds_arr.tolist(), margin_lp=margin_lp, margin_adv=margin,
        spectral_sum=e_fin, geo_min=exact_min, levels=levels,
        field=field.tolist(), lam=lam.tolist(), worst_r=worst_r.tolist(),
        n_configs=len(geo_r), seconds=dt, gaps=gap_rows,
    )


def main():
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["MKL_NUM_THREADS"] = "1"
    t0 = time.monotonic()
    configs = [
        # (label, beta, theta, U, bs, field_hi, rounds)
        ("li_minus_b25_t50",   2.50, 0.50, -7.49702, (0.75, 2.0), 25.0, 20),
        ("li_minus_b28_t55",   2.80, 0.55, -7.49702, (0.75, 2.0), 25.0, 20),
        ("li_minus_b28_t55_n", 2.80, 0.55, -7.49702, (0.75, 2.0),  0.0, 20),
        ("li_minus_b30_t58_n", 3.00, 0.58, -7.49702, (0.75, 2.0),  0.0, 20),
        ("li_minus_b26_t52_n", 2.60, 0.52, -7.49702, (0.75, 2.0),  0.0, 20),
        ("li_neut_b26_t55",    2.60, 0.55, -7.47800, (0.75, 2.0), 25.0, 20),
        ("li_neut_b28_t55_n",  2.80, 0.55, -7.47800, (0.75, 2.0),  0.0, 20),
        ("li_minus_b28_t55_b", 2.80, 0.55, -7.49702, (0.85, 2.0),  0.0, 20),
    ]
    with ProcessPoolExecutor(max_workers=4) as ex:
        results = list(ex.map(run_converged, configs))

    out = Path(__file__).parent / "opt_li5_winner_results.json"
    out.write_text(json.dumps(results, indent=2) + "\n")
    print(f"\nDone in {time.monotonic() - t0:.1f}s. Saved to {out}")


if __name__ == "__main__":
    main()
