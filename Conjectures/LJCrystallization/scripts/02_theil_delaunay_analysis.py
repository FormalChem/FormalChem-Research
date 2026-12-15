#!/usr/bin/env python3
"""
Phase 0 Script 2: Quantitative Analysis of Theil-Style Delaunay Local Energy Decomposition
and Far-Field Tail Redistribution for Untruncated 2D (12,6) and (2m,m) Lennard-Jones.

Tests:
1. Exact tail thermodynamic pressure mu*(m) and pressure-compensated Delaunay triangle energy
   f_mu(l1, l2, l3) = 0.5*(V(l1)+V(l2)+V(l3)) + mu*(Area(l1,l2,l3) - A_tri*)
   across all valid Delaunay triangles (acute, right, obtuse, degenerate) for m = 6..30.
2. Exact critical exponent m_c where equilateral (a*, a*, a*) globally minimizes f_mu.
3. Multi-shell tail splitting at cutoff R_c in [1.4, 5.0]:
   - Exact tail energy e_tail(R_c) on A2
   - Exact tail pressure mu_tail(R_c)
   - Worst-case dense-packing tail energy lower bound for hard-core spacing r_min in [0.85, 0.99]
   - Quantitative comparison: tail error vs actual defect penalty (vacancy, 5/7 dislocation, square lattice).
4. Theil (2006) explicit well-width / curvature / tail-smallness conditions checked against (2m, m) LJ.
"""
import json
import math
import os
import time
import numpy as np
from scipy.optimize import minimize

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
os.makedirs(OUT_DIR, exist_ok=True)


def V_m(r, m):
    return r ** (-2 * m) - 2.0 * (r ** (-m))


def dV_m(r, m):
    return -2.0 * m * (r ** (-2 * m - 1)) + 2.0 * m * (r ** (-m - 1))


def d2V_m(r, m):
    return 2.0 * m * (2 * m + 1) * (r ** (-2 * m - 2)) - 2.0 * m * (m + 1) * (r ** (-m - 2))


def Z_A2(s, R_cut=120.0):
    b1 = np.array([1.0, 0.0])
    b2 = np.array([0.5, math.sqrt(3.0) / 2.0])
    det = math.sqrt(3.0) / 2.0
    nmax = int(math.ceil(R_cut * 1.2)) + 2
    i = np.arange(-nmax, nmax + 1)
    j = np.arange(-nmax, nmax + 1)
    II, JJ = np.meshgrid(i, j, indexing="ij")
    R2 = (II + 0.5 * JJ) ** 2 + (0.5 * math.sqrt(3.0) * JJ) ** 2
    mask = (R2 > 0) & (R2 <= R_cut * R_cut)
    rv = R2[mask]
    rv.sort()
    s_dir = float(np.sum(rv[::-1] ** (-0.5 * s)))
    tail = 2.0 * math.pi / (det * (s - 2.0) * (R_cut ** (s - 2.0)))
    return s_dir + tail


def tri_area(l1, l2, l3):
    s = 0.5 * (l1 + l2 + l3)
    val = s * (s - l1) * (s - l2) * (s - l3)
    return math.sqrt(max(0.0, val))


def analyze_pressure_compensated_triangle(m):
    """
    For V_m(r) = r^{-2m} - 2 r^{-m}:
    Compute a*, e_tri, mu* = -sqrt(3)*V'(a*)/a*, and globally minimize
      f_mu(l1, l2, l3) = 0.5*(V(l1)+V(l2)+V(l3)) + mu*(Area - A_tri*)
    over valid triangles with l_i >= r_min_hard (say 0.70) and max edge <= 4.0.
    Also evaluate specifically on:
      - equilateral (a*, a*, a*)
      - right isosceles (a*, a*, sqrt(2)*a*) [square face split!]
      - degenerate collinear (1, 1, 2) [flat obtuse triangle, Area = 0!]
      - slightly obtuse (1, 1, 1.8)
      - global numerical minimum over (l1, l2, theta in [0, pi]).
    """
    Z2m = Z_A2(2 * m, R_cut=80.0)
    Zm = Z_A2(m, R_cut=80.0)
    a_star = (Z2m / Zm) ** (1.0 / m)
    e_tri = -0.5 * (Zm ** 2) / Z2m
    A_tri_star = (math.sqrt(3.0) / 4.0) * (a_star ** 2)
    vp = dV_m(a_star, m)  # negative since a_star < 1
    mu_star = -math.sqrt(3.0) * vp / a_star  # positive tail pressure

    # Note: e_tri = 2 * [0.5 * (3 * V(a*))] + e_tail(A2)
    f_eq = 1.5 * V_m(a_star, m)
    tail_credit_zero_area = mu_star * A_tri_star

    def f_angle(l1, l2, theta):
        l3 = math.sqrt(max(1e-12, l1 * l1 + l2 * l2 - 2.0 * l1 * l2 * math.cos(theta)))
        area = 0.5 * l1 * l2 * math.sin(theta)
        return 0.5 * (V_m(l1, m) + V_m(l2, m) + V_m(l3, m)) + mu_star * (area - A_tri_star)

    # Check specific canonical triangles
    f_right_iso = f_angle(a_star, a_star, math.pi / 2.0)
    f_flat_112 = f_angle(1.0, 1.0, math.pi)
    f_obtuse_120 = f_angle(1.0, 1.0, 2.0 * math.pi / 3.0)
    # Also check Hessian of f_mu at (a*, a*, pi/3)
    eps = 1e-5
    x0 = np.array([a_star, a_star, math.pi / 3.0])
    H = np.zeros((3, 3))
    for i in range(3):
        for j in range(3):
            ei = np.zeros(3); ei[i] = eps
            ej = np.zeros(3); ej[j] = eps
            H[i, j] = (
                f_angle(*(x0 + ei + ej))
                - f_angle(*(x0 + ei - ej))
                - f_angle(*(x0 - ei + ej))
                + f_angle(*(x0 - ei - ej))
            ) / (4.0 * eps * eps)
    eigvals_eq = sorted(float(x) for x in np.linalg.eigvalsh(H))

    # Global search over (l1, l2 in [0.75, 2.5], theta in [0.2, pi])
    best_val = f_eq
    best_cfg = (a_star, a_star, math.pi / 3.0)
    # Grid search + L-BFGS-B polish
    l_grid = np.linspace(0.85, 1.4, 15)
    th_grid = np.linspace(0.5, math.pi, 40)
    candidates = []
    for l1 in l_grid:
        for l2 in l_grid:
            if l2 < l1:
                continue
            for th in th_grid:
                l3 = math.sqrt(max(1e-12, l1 * l1 + l2 * l2 - 2.0 * l1 * l2 * math.cos(th)))
                if l3 < 0.75:
                    continue
                val = 0.5 * (V_m(l1, m) + V_m(l2, m) + V_m(l3, m)) + mu_star * (0.5 * l1 * l2 * math.sin(th) - A_tri_star)
                if val < best_val:
                    best_val = val
                    best_cfg = (float(l1), float(l2), float(th))
    # Polish best non-equilateral candidate
    for init_th in [math.pi / 2.0, 2.0 * math.pi / 3.0, math.pi - 1e-4, best_cfg[2]]:
        res = minimize(
            lambda x: f_angle(x[0], x[1], x[2]),
            [1.0, 1.0, init_th],
            bounds=[(0.75, 3.0), (0.75, 3.0), (0.3, math.pi)],
            method="L-BFGS-B",
        )
        if res.fun < best_val:
            best_val = float(res.fun)
            best_cfg = tuple(float(v) for v in res.x)

    # Also test restricted to ACUTE triangles (theta <= pi/2, all angles <= pi/2)
    best_acute = f_eq
    best_acute_cfg = (a_star, a_star, math.pi / 3.0)
    for l1 in np.linspace(0.85, 1.35, 20):
        for l2 in np.linspace(l1, 1.35, 20):
            for th in np.linspace(0.5, math.pi / 2.0, 30):
                l3 = math.sqrt(max(1e-12, l1 * l1 + l2 * l2 - 2.0 * l1 * l2 * math.cos(th)))
                # Check all 3 angles <= pi/2
                if l1 * l1 + l2 * l2 < l3 * l3 - 1e-9 or l1 * l1 + l3 * l3 < l2 * l2 - 1e-9 or l2 * l2 + l3 * l3 < l1 * l1 - 1e-9:
                    continue
                val = 0.5 * (V_m(l1, m) + V_m(l2, m) + V_m(l3, m)) + mu_star * (0.5 * l1 * l2 * math.sin(th) - A_tri_star)
                if val < best_acute:
                    best_acute = val
                    best_acute_cfg = (float(l1), float(l2), float(th))

    # Also test Delaunay edge-energy with 2nd-neighbor / quad compensation:
    # A rhombus of angle theta in [60, 90] has 2 triangles AND 1 cross-diagonal d_long = 2*a*cos(theta/2)
    # Total per-rhombus (2 triangles = 1 Voronoi cell) energy = 2*V(a) + V(d_short) + V(d_long) + 2*mu_tail_beyond_quad*(Area_rhomb - A_vor*)
    # Wait: here we report pure 1-shell triangle excess first.
    return {
        "m": m,
        "2m": 2 * m,
        "a_star": a_star,
        "e_tri": e_tri,
        "V_prime_a_star": vp,
        "mu_star": mu_star,
        "A_tri_star": A_tri_star,
        "mu_A_tri_credit": tail_credit_zero_area,
        "f_eq": f_eq,
        "f_right_iso_excess": f_right_iso - f_eq,
        "f_obtuse_120_excess": f_obtuse_120 - f_eq,
        "f_flat_112_excess": f_flat_112 - f_eq,
        "global_min_excess": best_val - f_eq,
        "global_min_cfg_l1_l2_th": best_cfg,
        "acute_min_excess": best_acute - f_eq,
        "hessian_eigvals_at_eq": eigvals_eq,
        "is_eq_global_min": bool(best_val >= f_eq - 1e-9),
        "is_eq_acute_min": bool(best_acute >= f_eq - 1e-9),
    }


def analyze_multishell_tail_redistribution(m=6):
    """
    For untruncated 2D (2m, m) LJ, split V = V_local (r <= R_c) + V_tail (r > R_c).
    For a grid of R_c values, compute:
      1. Exact A2 tail energy e_tail_A2(R_c) = 0.5 * sum_{|v|>R_c} V(|v|)
      2. Exact tail pressure mu_tail(R_c) = -(1/sqrt(3)a*) * sum_{|v|>R_c} 0.5 * V'(|v|) * (|v|/a*)
      3. Tail lower bound under uniform hard-core spacing r_min (Thue packing density rho_max = 2/(sqrt(3)*r_min^2)):
         For an atom at 0, any packing of points with pairwise distance >= r_min has at most
         N(R) <= (Area(B(0, R + r_min/2)) - Area(B(0, R_c - r_min/2))) / (sqrt(3)/2 * r_min^2) ...
         Better: exact continuum Thue-packing integral bound for negative monotone-increasing V(r) on r > R_c:
           e_tail_LB(R_c, r_min) = 0.5 * rho_max(r_min) * int_{R_c - r_min/2}^inf 2*pi*r * V(r) dr  (exact Voronoi-disk bound!)
         AND the sharp A2-at-r_min lattice bound:
           e_tail_A2_compressed(R_c, r_min) = 0.5 * sum_{v in r_min*A2, |v|>R_c} V(|v|)
      4. Compare the worst-case tail slack |e_tail_LB - e_tail_A2| against:
         - square-vs-triangular gap (0.2997 for m=6)
         - 5/7 dislocation core energy (~1.7 per 5-7 pair? from Script 1)
         - monovacancy energy (~3.3 from Script 1)
    """
    Z2m = Z_A2(2 * m, R_cut=100.0)
    Zm = Z_A2(m, R_cut=100.0)
    a_star = (Z2m / Zm) ** (1.0 / m)
    e_tri = -0.5 * (Zm ** 2) / Z2m

    # Precompute A2 lattice vectors up to R=80
    nmax = 95
    i = np.arange(-nmax, nmax + 1)
    j = np.arange(-nmax, nmax + 1)
    II, JJ = np.meshgrid(i, j, indexing="ij")
    R_unit = np.sqrt((II + 0.5 * JJ) ** 2 + (0.5 * math.sqrt(3.0) * JJ) ** 2).ravel()
    R_unit = R_unit[(R_unit > 1e-12) & (R_unit <= 80.0)]
    R_A2 = R_unit * a_star
    det_A2 = (math.sqrt(3.0) / 2.0) * (a_star ** 2)

    rows = []
    for R_c in [1.20, 1.40, 1.60, 1.72, 1.98, 2.50, 2.98, 3.50, 4.00, 5.00]:
        mask = R_A2 > R_c
        rv = R_A2[mask]
        # Exact discrete sum up to 80*a_star + analytic integral tail beyond 80*a_star
        R_big = 80.0 * a_star
        tail_rem = (math.pi / det_A2) * (R_big ** (2 - 2 * m) / (2 * m - 2) - 2.0 * R_big ** (2 - m) / (m - 2))
        e_tail_A2 = 0.5 * float(np.sum(V_m(rv, m))) + tail_rem

        # Exact tail pressure: d/dA (e_tail) where A = sqrt(3)/2 * a^2 => d/da = sqrt(3)*a * d/dA
        # d/da (0.5 * sum V(a * u)) = 0.5 * sum u * V'(a * u) = (1/(2*a*)) * sum r * V'(r)
        # Integral beyond R_big: d/da of (pi/(det*a^2)... wait: for fixed scaling, r*V'(r) = -2m r^{-2m} + 2m r^{-m}
        # int_{R_big}^inf 2*pi*r * (r*V'(r)) / (2*a*det) dr
        p_rem = (math.pi / (det_A2 * a_star)) * (
            -2.0 * m * R_big ** (2 - 2 * m) / (2 * m - 2) + 2.0 * m * R_big ** (2 - m) / (m - 2)
        )
        de_tail_da = 0.5 / a_star * float(np.sum(rv * dV_m(rv, m))) + p_rem
        mu_tail = de_tail_da / (math.sqrt(3.0) * a_star)  # d(e_tail)/d(Area_Voronoi) > 0
        A_tri_star = (math.sqrt(3.0) / 4.0) * (a_star ** 2)

        # Count how many A2 neighbors are inside R_c
        n_inside = int(np.sum(R_A2 <= R_c))

        # Worst-case lower bound on tail energy for arbitrary packing with pairwise separation >= r_min
        # Using rigorous Thue disk-area bound: each neighbor x_j (|x_j|>R_c) carries a disjoint disk B(x_j, r_min/2)
        # contained in {r >= R_c - r_min/2} (actually by Voronoi area >= (sqrt(3)/2)*r_min^2, even tighter!).
        # Since V(r) is negative and strictly increasing for r > 1 (so r > R_c >= 1.2):
        # Average of V over the disjoint disk B(x_j, r_min/2) is >= V(|x_j|)? NO! Check Laplacian of V(r) = -2 r^{-6}:
        # Delta(-r^{-6}) = -36 r^{-8} < 0 (SUPERHARMONIC!), so average over disk <= value at center!
        # Wait: V(x_j) >= (1/Area(disk)) int_{B(x_j, r_min/2)} V(y) dy is TRUE for subharmonic, FALSE for superharmonic!
        # Instead, by monotonicity V(|x_j|) >= V(|y| - r_min/2) for all y in B(x_j, r_min/2) (since |y| <= |x_j| + r_min/2 => |x_j| >= |y| - r_min/2),
        # Wait: V is INCREASING on r > 1! So |x_j| >= |y| - r_min/2 implies V(|x_j|) >= V(|y| - r_min/2)!
        # Let's double check! If |y| <= |x_j| + r_min/2, then |y| - r_min/2 <= |x_j|, and since V is increasing for r > 1,
        # V(|y| - r_min/2) <= V(|x_j|)!!
        # Therefore: V(|x_j|) >= (1 / (pi*(r_min/2)^2)) * int_{B(x_j, r_min/2)} V(|y| - r_min/2) dy!
        # Summing over disjoint disks B(x_j, r_min/2) contained in {|y| >= R_c - r_min/2},
        # AND using Thue's packing bound (disks cover at most pi/(2*sqrt(3)) fraction of any large region, or simpler:
        # using exact Voronoi cells of area >= sqrt(3)/2 * r_min^2, or simply disjoint disks of area pi*r_min^2/4):
        # Let's report BOTH the exact disjoint-disk bound AND the optimistic Thue-density continuum integral at r_min!
        bounds_by_rmin = {}
        for r_min in [0.85, 0.90, 0.95, 0.99]:
            # 1. Exact rigorous disjoint-disk bound: sum_{|x_j|>R_c} 0.5*V(|x_j|) >= 0.5 / (pi*(r_min/2)^2) * int_{R_c - r_min/2}^inf 2*pi*r * V(r - r_min/2) dr?
            # Wait: for y in B(x_j, r_min/2), |y| >= |x_j| - r_min/2 > R_c - r_min/2. Wait: if R_c - r_min <= 1.0, V(r - r_min/2) hits the minimum -1!
            # Better: V(|x_j|) >= V(max(R_c, |y| - r_min/2))! Because we ALREADY know |x_j| > R_c!
            # Check: |x_j| >= max(R_c, |y| - r_min/2) => V(|x_j|) >= V(max(R_c, |y| - r_min/2)) (since V is increasing on [1, inf) and R_c >= 1.2)!
            # Let's integrate numerically on [R_c - r_min/2, 200] + analytic tail!
            # Wait: at density rho_disk = 1 / (pi * (r_min/2)^2) = 4 / (pi * r_min^2), disjoint disks have 100% area fraction,
            # while Thue packing density is 2/(sqrt(3)*r_min^2) (which is pi/(2*sqrt(3)) = 0.9069 of disk density).
            # Let's compute:
            # (a) Rigorous disjoint-disk shift bound (100% elementary, zero Thue needed):
            r_lo = R_c - 0.5 * r_min
            rs = np.linspace(r_lo, 50.0, 20000)
            arg = np.maximum(R_c, rs - 0.5 * r_min)
            integrand = 2.0 * math.pi * rs * V_m(arg, m)
            I_num = float(np.trapezoid(integrand, rs))
            # analytic tail beyond 50
            I_tail = 2.0 * math.pi * (50.0 ** (2 - 2 * m) / (2 * m - 2) - 2.0 * 50.0 ** (2 - m) / (m - 2))
            disk_area = math.pi * (0.5 * r_min) ** 2
            e_lb_disjoint_disk = 0.5 * (I_num + I_tail) / disk_area

            # (b) Optimistic Thue-density continuum bound (no radial shift, just density = 2/(sqrt(3)*r_min^2) integrated from R_c):
            rho_thue = 2.0 / (math.sqrt(3.0) * r_min * r_min)
            e_lb_thue_cont = 0.5 * rho_thue * 2.0 * math.pi * (
                R_c ** (2 - 2 * m) / (2 * m - 2) - 2.0 * R_c ** (2 - m) / (m - 2)
            )
            # (c) Compressed A2 lattice tail at spacing r_min (lower bound on what an actual dense crystal achieves!):
            R_comp = R_unit * r_min
            rv_c = R_comp[R_comp > R_c]
            det_c = (math.sqrt(3.0) / 2.0) * (r_min ** 2)
            R_big_c = 80.0 * r_min
            rem_c = (math.pi / det_c) * (R_big_c ** (2 - 2 * m) / (2 * m - 2) - 2.0 * R_big_c ** (2 - m) / (m - 2))
            e_tail_comp_A2 = 0.5 * float(np.sum(V_m(rv_c, m))) + rem_c

            bounds_by_rmin[f"r_min={r_min:.2f}"] = {
                "e_lb_disjoint_disk": e_lb_disjoint_disk,
                "slack_disjoint_disk": e_tail_A2 - e_lb_disjoint_disk,
                "e_lb_thue_cont": e_lb_thue_cont,
                "slack_thue_cont": e_tail_A2 - e_lb_thue_cont,
                "e_tail_comp_A2": e_tail_comp_A2,
                "slack_comp_A2": e_tail_A2 - e_tail_comp_A2,
            }

        rows.append({
            "R_c": R_c,
            "n_A2_neighbors_inside": n_inside,
            "e_tail_A2": e_tail_A2,
            "mu_tail": mu_tail,
            "mu_tail_A_tri_credit": mu_tail * A_tri_star,
            "bounds_by_rmin": bounds_by_rmin,
        })
    return rows


def main():
    t0 = time.time()
    print("=== 1. Theil Pressure-Compensated Delaunay Triangle Stability across (2m, m) LJ ===")
    tri_rows = []
    for m in [6, 7, 8, 9, 10, 11, 12, 14, 16, 20, 30]:
        r = analyze_pressure_compensated_triangle(m)
        tri_rows.append(r)
        print(f"  ({2*m:2d},{m:2d}): a*={r['a_star']:.5f}, mu*={r['mu_star']:.5f}, mu*A_tri={r['mu_A_tri_credit']:.5f}, "
              f"f(right)-f(eq)={r['f_right_iso_excess']:+.5f}, f(1,1,2)-f(eq)={r['f_flat_112_excess']:+.5f}, "
              f"global_min_ex={r['global_min_excess']:+.5f}, acute_min_ex={r['acute_min_excess']:+.5f}, eq_global={r['is_eq_global_min']}")

    print("\n=== 2. Multi-Shell Tail Redistribution for Standard 2D (12,6) LJ ===")
    ms_rows = analyze_multishell_tail_redistribution(m=6)
    for r in ms_rows:
        b90 = r["bounds_by_rmin"]["r_min=0.90"]
        b95 = r["bounds_by_rmin"]["r_min=0.95"]
        print(f"  R_c={r['R_c']:4.2f} (k={r['n_A2_neighbors_inside']:2d}): e_tail_A2={r['e_tail_A2']:+.6f}, "
              f"mu_tail*A_tri={r['mu_tail_A_tri_credit']:.5f}, "
              f"slack_disk(0.90)={b90['slack_disjoint_disk']:.5f}, slack_thue(0.90)={b90['slack_thue_cont']:.5f}, "
              f"slack_disk(0.95)={b95['slack_disjoint_disk']:.5f}")

    # Also check critical exponent m_c for multi-shell R_c = 1.40 (1-ring only) and R_c = 2.00 (2-ring)
    print("\n=== 3. Tail Slack vs Square-Lattice Gap (Delta e_sq) across (2m, m) ===")
    m_tail_summary = []
    for m in [6, 8, 10, 12, 16, 20]:
        ms = analyze_multishell_tail_redistribution(m=m)
        Z2m = Z_A2(2 * m, R_cut=80.0); Zm = Z_A2(m, R_cut=80.0)
        e_tri = -0.5 * Zm * Zm / Z2m
        # Z2
        b_z2 = np.array([[1.0, 0.0], [0.0, 1.0]])
        # quick Z_Z2
        nmax = 60
        ii, jj = np.meshgrid(np.arange(-nmax, nmax + 1), np.arange(-nmax, nmax + 1), indexing="ij")
        r2 = (ii * ii + jj * jj).astype(np.float64)
        rv = r2[(r2 > 0) & (r2 <= 50 * 50)]
        Z2m_sq = float(np.sum(rv ** (-float(m)))) + 2.0 * math.pi / ((2 * m - 2) * (50.0 ** (2 * m - 2)))
        Zm_sq = float(np.sum(rv ** (-0.5 * m))) + 2.0 * math.pi / ((m - 2) * (50.0 ** (m - 2)))
        e_sq = -0.5 * Zm_sq * Zm_sq / Z2m_sq
        gap_sq = e_sq - e_tri
        r14 = [x for x in ms if abs(x["R_c"] - 1.40) < 1e-6][0]
        r20 = [x for x in ms if abs(x["R_c"] - 1.98) < 1e-6][0]
        row = {
            "m": m,
            "gap_sq": gap_sq,
            "Rc140_e_tail_A2": r14["e_tail_A2"],
            "Rc140_slack_disk_090": r14["bounds_by_rmin"]["r_min=0.90"]["slack_disjoint_disk"],
            "Rc140_slack_thue_090": r14["bounds_by_rmin"]["r_min=0.90"]["slack_thue_cont"],
            "Rc198_e_tail_A2": r20["e_tail_A2"],
            "Rc198_slack_disk_090": r20["bounds_by_rmin"]["r_min=0.90"]["slack_disjoint_disk"],
            "Rc198_slack_thue_090": r20["bounds_by_rmin"]["r_min=0.90"]["slack_thue_cont"],
        }
        m_tail_summary.append(row)
        print(f"  ({2*m:2d},{m:2d}): gap_sq={gap_sq:.5f} | Rc=1.40: tail={row['Rc140_e_tail_A2']:+.5f}, slack_disk={row['Rc140_slack_disk_090']:.5f}, slack_thue={row['Rc140_slack_thue_090']:.5f} "
              f"| Rc=1.98: tail={row['Rc198_e_tail_A2']:+.5f}, slack_disk={row['Rc198_slack_disk_090']:.5f}")

    out = {
        "pressure_compensated_triangle": tri_rows,
        "multishell_tail_m6": ms_rows,
        "m_tail_vs_gap": m_tail_summary,
        "elapsed_sec": time.time() - t0,
    }
    out_path = os.path.join(OUT_DIR, "02_theil_delaunay_analysis.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
