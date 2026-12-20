#!/usr/bin/env python3
"""
Phase 0 Script 1: Exact 2D & 3D Untruncated Lennard-Jones Lattice Baselines,
Competing Periodic Tilings, Relaxed Topological Defects, and (2m, m) Exponent Sweep.

Potential: V_m(r) = r^{-2m} - 2 r^{-m}  (standard (12,6) LJ has m = 6, min V(1) = -1).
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


def epstein_zeta_2d_direct(basis, s, R_cut=200.0):
    """Direct sum of |v|^{-s} over v in Z*b1 + Z*b2 \ {0} up to R_cut, plus continuous tail integral."""
    b1, b2 = np.asarray(basis[0], float), np.asarray(basis[1], float)
    det = abs(b1[0] * b2[1] - b1[1] * b2[0])
    # Max index bound
    B = np.column_stack([b1, b2])
    Binv = np.linalg.inv(B)
    n1_max = int(math.ceil(R_cut * np.linalg.norm(Binv[0]))) + 2
    n2_max = int(math.ceil(R_cut * np.linalg.norm(Binv[1]))) + 2

    i = np.arange(-n1_max, n1_max + 1)
    j = np.arange(-n2_max, n2_max + 1)
    II, JJ = np.meshgrid(i, j, indexing="ij")
    X = II * b1[0] + JJ * b2[0]
    Y = II * b1[1] + JJ * b2[1]
    R2 = X * X + Y * Y
    mask = (R2 > 0) & (R2 <= R_cut * R_cut)
    r2_vals = R2[mask]
    # Sort descending to sum small terms first for high floating precision
    r2_vals.sort()
    s_direct = float(np.sum(r2_vals[::-1] ** (-0.5 * s)))
    # Continuous tail integral for r > R_cut: (1/det) * int_{R_cut}^inf 2*pi*r * r^{-s} dr = 2*pi / (det * (s-2) * R_cut^{s-2})
    tail = 2.0 * math.pi / (det * (s - 2.0) * (R_cut ** (s - 2.0)))
    return s_direct + tail, s_direct, tail


def exact_Z_A2_analytic(k):
    """Exact analytic Z_{A_2}(2k) = 6 * zeta(k) * L(k, chi_{-3}) for integer k >= 2."""
    # High-precision partial sum of zeta(k) and L(k, chi_{-3})
    N = 200000
    n = np.arange(N, 0, -1, dtype=np.float64)
    zeta_k = float(np.sum(n ** (-k)))
    # tail for zeta: N^{1-k}/(k-1)
    zeta_k += (N ** (1 - k)) / (k - 1)
    chi = np.zeros(N, dtype=np.float64)
    mod3 = np.arange(N, 0, -1) % 3
    chi[mod3 == 1] = 1.0
    chi[mod3 == 2] = -1.0
    L_k = float(np.sum(chi * (n ** (-k))))
    return 6.0 * zeta_k * L_k


def exact_Z_Z2_analytic(k):
    """Exact analytic Z_{Z^2}(2k) = 4 * zeta(k) * L(k, chi_{-4}) for integer k >= 2."""
    N = 200000
    n = np.arange(N, 0, -1, dtype=np.float64)
    zeta_k = float(np.sum(n ** (-k))) + (N ** (1 - k)) / (k - 1)
    mod4 = np.arange(N, 0, -1) % 4
    chi = np.zeros(N, dtype=np.float64)
    chi[mod4 == 1] = 1.0
    chi[mod4 == 3] = -1.0
    L_k = float(np.sum(chi * (n ** (-k))))
    return 4.0 * zeta_k * L_k


def multi_basis_energy_2d(lattice_basis, motifs, s1=12, s2=6, R_cut=120.0):
    """
    Compute per-particle Epstein sums (Z_s1, Z_s2) for a multi-atom periodic crystal in 2D.
    motifs: list of fractional or Cartesian positions in one unit cell (Cartesian).
    Returns optimal uniform scale a*, e*, Z_s1, Z_s2.
    """
    b1, b2 = np.asarray(lattice_basis[0], float), np.asarray(lattice_basis[1], float)
    det = abs(b1[0] * b2[1] - b1[1] * b2[0])
    M = len(motifs)
    motifs = np.asarray(motifs, float)
    B = np.column_stack([b1, b2])
    Binv = np.linalg.inv(B)
    n1_max = int(math.ceil((R_cut + 5.0) * np.linalg.norm(Binv[0]))) + 2
    n2_max = int(math.ceil((R_cut + 5.0) * np.linalg.norm(Binv[1]))) + 2

    i = np.arange(-n1_max, n1_max + 1)
    j = np.arange(-n2_max, n2_max + 1)
    II, JJ = np.meshgrid(i, j, indexing="ij")
    LX = (II * b1[0] + JJ * b2[0]).ravel()
    LY = (II * b1[1] + JJ * b2[1]).ravel()

    Z1_tot = 0.0
    Z2_tot = 0.0
    for a in range(M):
        for b in range(M):
            dx = LX + (motifs[b, 0] - motifs[a, 0])
            dy = LY + (motifs[b, 1] - motifs[a, 1])
            r2 = dx * dx + dy * dy
            mask = (r2 > 1e-12) & (r2 <= R_cut * R_cut)
            rv = r2[mask]
            rv.sort()
            Z1_tot += float(np.sum(rv[::-1] ** (-0.5 * s1)))
            Z2_tot += float(np.sum(rv[::-1] ** (-0.5 * s2)))
    # Per particle average + tail (density = M / det)
    rho = M / det
    Z1 = Z1_tot / M + 2.0 * math.pi * rho / ((s1 - 2.0) * (R_cut ** (s1 - 2.0)))
    Z2 = Z2_tot / M + 2.0 * math.pi * rho / ((s2 - 2.0) * (R_cut ** (s2 - 2.0)))
    a_star = (Z1 / Z2) ** (1.0 / (s1 - s2))
    e_star = 0.5 * (Z1 * (a_star ** (-s1)) - 2.0 * Z2 * (a_star ** (-s2)))
    return a_star, e_star, Z1, Z2, rho / (a_star ** 2)


def shells_A2(a_star, R_max=10.0):
    """Shell-by-shell energy decomposition of A2 at scale a_star."""
    b1 = np.array([1.0, 0.0])
    b2 = np.array([0.5, math.sqrt(3.0) / 2.0])
    nmax = int(math.ceil(R_max / a_star * 1.5)) + 2
    shell_counts = {}
    for m in range(-nmax, nmax + 1):
        for n in range(-nmax, nmax + 1):
            if m == 0 and n == 0:
                continue
            q = m * m + m * n + n * n
            if math.sqrt(q) * a_star <= R_max:
                shell_counts[q] = shell_counts.get(q, 0) + 1
    rows = []
    cum = 0.0
    for q in sorted(shell_counts.keys()):
        cnt = shell_counts[q]
        r = math.sqrt(q) * a_star
        v = r ** (-12) - 2.0 * (r ** (-6))
        contrib = 0.5 * cnt * v
        cum += contrib
        rows.append({
            "q_int": q,
            "r_over_a": math.sqrt(q),
            "r": r,
            "multiplicity": cnt,
            "V_r": v,
            "half_mult_V": contrib,
            "cum_energy": cum,
        })
    return rows


def lj_periodic_energy_and_grad(coords_flat, Lx, Ly, R_cut=8.0, tail_corr=True):
    """
    Periodic 2D untruncated (12,6) LJ energy & gradient with large cutoff R_cut
    plus exact homogeneous tail beyond R_cut (or direct images).
    Here we sum all periodic images with |dx|<=Lx/2, |dy|<=Ly/2 (minimum image if R_cut < min(Lx,Ly)/2).
    """
    X = coords_flat.reshape(-1, 2)
    N = len(X)
    dx = X[:, None, 0] - X[None, :, 0]
    dy = X[:, None, 1] - X[None, :, 1]
    dx -= Lx * np.round(dx / Lx)
    dy -= Ly * np.round(dy / Ly)
    r2 = dx * dx + dy * dy
    np.fill_diagonal(r2, np.inf)
    mask = r2 < (R_cut * R_cut)

    inv_r2 = np.zeros_like(r2)
    inv_r2[mask] = 1.0 / r2[mask]
    inv_r6 = inv_r2 ** 3
    inv_r12 = inv_r6 ** 2
    E_pair = 0.5 * float(np.sum(inv_r12 - 2.0 * inv_r6))

    # dV/dr * (1/r) = (-12 r^{-14} + 12 r^{-8})
    coeff = -12.0 * (inv_r12 - inv_r6) * inv_r2
    gx = np.sum(coeff * dx, axis=1)
    gy = np.sum(coeff * dy, axis=1)
    grad = np.column_stack([gx, gy]).ravel()
    return E_pair, grad


def lj_periodic_exact_energy(X, Lx, Ly, img_range=3, R_cut=40.0):
    """High-precision periodic energy including multiple image shells + continuous tail beyond R_cut."""
    N = len(X)
    area = Lx * Ly
    dx0 = X[:, None, 0] - X[None, :, 0]
    dy0 = X[:, None, 1] - X[None, :, 1]
    E_tot = 0.0
    # Self-image interaction (i == j, (nx, ny) != (0,0))
    for nx in range(-img_range, img_range + 1):
        for ny in range(-img_range, img_range + 1):
            dx = dx0 + nx * Lx
            dy = dy0 + ny * Ly
            r2 = dx * dx + dy * dy
            if nx == 0 and ny == 0:
                np.fill_diagonal(r2, np.inf)
            mask = r2 <= R_cut * R_cut
            rv = r2[mask]
            if rv.size > 0:
                inv6 = rv ** (-3.0)
                E_tot += 0.5 * float(np.sum(inv6 * inv6 - 2.0 * inv6))
    # Continuous tail for r > R_cut: per particle 0.5 * rho * 2*pi * (R_cut^{-10}/10 - 2*R_cut^{-4}/4)
    rho = N / area
    tail_per_atom = math.pi * rho * (R_cut ** (-10) / 10.0 - 0.5 * (R_cut ** (-4)))
    return E_tot + N * tail_per_atom


def make_rect_A2_supercell(nx, ny, a):
    """Create rectangular periodic supercell of A2 lattice with 2*nx*ny atoms."""
    Lx = nx * a
    Ly = ny * math.sqrt(3.0) * a
    pts = []
    for ix in range(nx):
        for iy in range(ny):
            pts.append([ix * a, iy * math.sqrt(3.0) * a])
            pts.append([(ix + 0.5) * a, (iy + 0.5) * math.sqrt(3.0) * a])
    return np.array(pts, float), Lx, Ly


def compute_defects(a_star, e_tri):
    """Compute relaxed excess energies of vacancy, interstitial, dislocation dipole, and tilt grain boundary."""
    results = {}

    # 1. Monovacancy in 16 x 10 supercell (N0 = 320 -> N = 319)
    nx, ny = 16, 10
    pts0, Lx, Ly = make_rect_A2_supercell(nx, ny, a_star)
    R_cut = min(Lx, Ly) * 0.48
    E0_ref = lj_periodic_exact_energy(pts0, Lx, Ly, img_range=4, R_cut=45.0)
    e0_check = E0_ref / len(pts0)

    # Remove center atom
    center = np.array([Lx / 2.0, Ly / 2.0])
    idx_rm = int(np.argmin(np.linalg.norm(pts0 - center, axis=1)))
    pts_vac = np.delete(pts0, idx_rm, axis=0)
    E_vac_unrel = lj_periodic_exact_energy(pts_vac, Lx, Ly, img_range=4, R_cut=45.0)
    dE_vac_unrel = E_vac_unrel - len(pts_vac) * e_tri

    res_vac = minimize(
        lj_periodic_energy_and_grad,
        pts_vac.ravel(),
        args=(Lx, Ly, R_cut),
        jac=True,
        method="L-BFGS-B",
        options={"gtol": 1e-10, "ftol": 1e-15, "maxiter": 1000},
    )
    pts_vac_rel = res_vac.x.reshape(-1, 2)
    E_vac_rel = lj_periodic_exact_energy(pts_vac_rel, Lx, Ly, img_range=4, R_cut=45.0)
    dE_vac_rel = E_vac_rel - len(pts_vac_rel) * e_tri
    results["monovacancy"] = {
        "N": len(pts_vac),
        "Lx": Lx, "Ly": Ly,
        "e_tri_check_err": abs(e0_check - e_tri),
        "dE_unrelaxed": dE_vac_unrel,
        "dE_relaxed": dE_vac_rel,
        "grad_norm": float(np.linalg.norm(res_vac.jac)),
    }

    # 2. Self-interstitial (add 1 atom at triangle centroid near center)
    c_pt = pts0[idx_rm]
    new_pt = c_pt + np.array([0.5 * a_star, a_star / (2.0 * math.sqrt(3.0))])
    pts_int = np.vstack([pts0, new_pt])
    res_int = minimize(
        lj_periodic_energy_and_grad,
        pts_int.ravel(),
        args=(Lx, Ly, R_cut),
        jac=True,
        method="L-BFGS-B",
        options={"gtol": 1e-10, "ftol": 1e-15, "maxiter": 2000},
    )
    pts_int_rel = res_int.x.reshape(-1, 2)
    E_int_rel = lj_periodic_exact_energy(pts_int_rel, Lx, Ly, img_range=4, R_cut=45.0)
    dE_int_rel = E_int_rel - len(pts_int_rel) * e_tri
    results["interstitial"] = {
        "N": len(pts_int),
        "dE_relaxed": dE_int_rel,
        "grad_norm": float(np.linalg.norm(res_int.jac)),
    }

    # 3. 5-7-5-7 Dislocation Dipole (remove a half-row segment of 3 atoms in a 20x12 cell, or Stone-Wales rotation)
    nx_d, ny_d = 20, 12
    pts_d0, Lx_d, Ly_d = make_rect_A2_supercell(nx_d, ny_d, a_star)
    R_cut_d = min(Lx_d, Ly_d) * 0.48
    # Stone-Wales / 5-7-5-7 bound dislocation pair: rotate a central bond by 90 deg and relax
    center_d = np.array([Lx_d / 2.0, Ly_d / 2.0])
    dists_c = np.linalg.norm(pts_d0 - center_d, axis=1)
    i1 = int(np.argmin(dists_c))
    # find right neighbor of i1
    d_from_i1 = np.linalg.norm(pts_d0 - (pts_d0[i1] + np.array([a_star, 0.0])), axis=1)
    i2 = int(np.argmin(d_from_i1))
    mid = 0.5 * (pts_d0[i1] + pts_d0[i2])
    # Also create a separated dislocation dipole by removing a 2-atom platelet (creates two opposite 5-7 cores)
    pts_dip = pts_d0.copy()
    # Remove 2 adjacent atoms in a horizontal row (divacancy -> collapses into 5-7-5-7 dipole!)
    pts_dip = np.delete(pts_dip, [i1, i2], axis=0)
    # Perturb slightly to break symmetry
    rng = np.random.default_rng(42)
    pts_dip += rng.normal(0.0, 0.02, size=pts_dip.shape)
    res_dip = minimize(
        lj_periodic_energy_and_grad,
        pts_dip.ravel(),
        args=(Lx_d, Ly_d, R_cut_d),
        jac=True,
        method="L-BFGS-B",
        options={"gtol": 1e-9, "ftol": 1e-15, "maxiter": 3000},
    )
    pts_dip_rel = res_dip.x.reshape(-1, 2)
    E_dip_rel = lj_periodic_exact_energy(pts_dip_rel, Lx_d, Ly_d, img_range=3, R_cut=45.0)
    dE_dip_rel = E_dip_rel - len(pts_dip_rel) * e_tri

    # Count Delaunay / coordination numbers in relaxed dipole
    from scipy.spatial import Delaunay
    # Tile 3x3 for periodic Delaunay
    tiled = []
    for ox in (-1, 0, 1):
        for oy in (-1, 0, 1):
            if ox == 0 and oy == 0:
                continue
            tiled.append(pts_dip_rel + np.array([ox * Lx_d, oy * Ly_d]))
    all_pts = np.vstack([pts_dip_rel] + tiled)
    tri = Delaunay(all_pts)
    N_dip = len(pts_dip_rel)
    deg = np.zeros(N_dip, dtype=int)
    adj = [set() for _ in range(N_dip)]
    for simplex in tri.simplices:
        for u_idx in range(3):
            u = simplex[u_idx]
            if u < N_dip:
                for v_idx in range(3):
                    if u_idx != v_idx:
                        adj[u].add(simplex[v_idx])
    for u in range(N_dip):
        deg[u] = len(adj[u])
    deg_hist = {int(k): int(np.sum(deg == k)) for k in sorted(set(deg))}
    results["divacancy_57_dipole"] = {
        "N": N_dip,
        "dE_relaxed": dE_dip_rel,
        "dE_per_removed_atom": dE_dip_rel / 2.0,
        "delaunay_degree_hist": deg_hist,
        "grad_norm": float(np.linalg.norm(res_dip.jac)),
    }

    # 4. Separated 5-7 Dislocation Dipole (remove 4 atoms in a vertical column of 2-atom width -> glide dipole)
    # Better: remove 4 consecutive atoms along a close-packed line to form a separated pair of 5-7 dislocations
    # Distance between cores ~ 4*a
    pts_sep = pts_d0.copy()
    # Select 4 atoms along x near y = Ly_d/2
    row_mask = np.abs(pts_sep[:, 1] - pts_d0[i1, 1]) < 0.1 * a_star
    row_indices = np.where(row_mask)[0]
    row_indices = row_indices[np.argsort(pts_sep[row_indices, 0])]
    mid_idx = len(row_indices) // 2
    rm4 = row_indices[mid_idx - 2: mid_idx + 2]
    pts_sep = np.delete(pts_sep, rm4, axis=0)
    # Slightly close the gap vertically to nucleate dislocation dipole rather than void
    for k in range(len(pts_sep)):
        if abs(pts_sep[k, 0] - center_d[0]) < 2.5 * a_star:
            if pts_sep[k, 1] > pts_d0[i1, 1] + 0.1:
                pts_sep[k, 1] -= 0.35 * a_star
            elif pts_sep[k, 1] < pts_d0[i1, 1] - 0.1:
                pts_sep[k, 1] += 0.35 * a_star
    res_sep = minimize(
        lj_periodic_energy_and_grad,
        pts_sep.ravel(),
        args=(Lx_d, Ly_d, R_cut_d),
        jac=True,
        method="L-BFGS-B",
        options={"gtol": 1e-9, "ftol": 1e-15, "maxiter": 4000},
    )
    pts_sep_rel = res_sep.x.reshape(-1, 2)
    E_sep_rel = lj_periodic_exact_energy(pts_sep_rel, Lx_d, Ly_d, img_range=3, R_cut=45.0)
    dE_sep_rel = E_sep_rel - len(pts_sep_rel) * e_tri
    tiled_s = [pts_sep_rel + np.array([ox * Lx_d, oy * Ly_d]) for ox in (-1, 0, 1) for oy in (-1, 0, 1) if not (ox == 0 and oy == 0)]
    tri_s = Delaunay(np.vstack([pts_sep_rel] + tiled_s))
    N_sep = len(pts_sep_rel)
    adj_s = [set() for _ in range(N_sep)]
    for simplex in tri_s.simplices:
        for u_idx in range(3):
            u = simplex[u_idx]
            if u < N_sep:
                for v_idx in range(3):
                    if u_idx != v_idx:
                        adj_s[u].add(simplex[v_idx])
    deg_s = np.array([len(a) for a in adj_s])
    deg_hist_s = {int(k): int(np.sum(deg_s == k)) for k in sorted(set(deg_s))}
    results["separated_57_dipole"] = {
        "N": N_sep,
        "dE_relaxed": dE_sep_rel,
        "dE_per_57_pair": dE_sep_rel / 2.0,
        "delaunay_degree_hist": deg_hist_s,
        "grad_norm": float(np.linalg.norm(res_sep.jac)),
    }

    # 5. Symmetric Tilt Grain Boundary (Sigma=7, misorientation ~21.79 deg: (2,1) & (1,2) vectors)
    # A2 vector v = (2, 1) has length sqrt(2^2 + 2 + 1) = sqrt(7) * a
    # Build two grains of width ~10a each in a periodic strip of height Ly_gb = sqrt(7)*a*2
    theta = math.atan2(math.sqrt(3.0) / 2.0, 2.5)  # angle of (2,1) vector: (2.5, sqrt(3)/2)
    # Actually rotate A2 by +theta and -theta so y-axis is along (2,1) and (2,1) reflected
    # Period along GB (y): L_gb = sqrt(7) * a. Perpendicular lattice spacing: d_perp = (sqrt(3)/2)/sqrt(7) * a * 7 = sqrt(21)/2 * a?
    # Let's construct exact CSL bicrystal for Sigma=7:
    # In A2 with e1=(1,0), e2=(1/2, sqrt(3)/2):
    # u = 2*e1 + e2 = (2.5, sqrt(3)/2), |u| = sqrt(7)
    # v_orth = -e1 + 5*e2? Check dot(2*e1+e2, p*e1+q*e2) = 2p + (2q+p)/2 + q = 2.5p + 2q = 0 => p=-4, q=5!
    # |v_orth|^2 = 16 - 20 + 25 = 21 = 3 * 7. Area = |u|*|v_orth| = 7*sqrt(3) = 14 * (sqrt(3)/2) -> 14 atoms per CSL cell!
    u_vec = np.array([2.5, math.sqrt(3.0) / 2.0])
    v_vec = np.array([-4.0 + 2.5, 5.0 * math.sqrt(3.0) / 2.0])  # (-1.5, 2.5*sqrt(3))
    assert abs(np.dot(u_vec, v_vec)) < 1e-12
    # Unit vectors along GB (y) and normal (x)
    ey = u_vec / np.linalg.norm(u_vec)
    ex = v_vec / np.linalg.norm(v_vec)
    # Generate all A2 points in [0, 2*|v_vec|) x [0, 2*|u_vec|)
    Lx_half = 3.0 * np.linalg.norm(v_vec) * a_star
    Ly_gb = 2.0 * np.linalg.norm(u_vec) * a_star
    grain1 = []
    for m in range(-30, 31):
        for n in range(-30, 31):
            p = (m * np.array([1.0, 0.0]) + n * np.array([0.5, math.sqrt(3.0) / 2.0])) * a_star
            x = np.dot(p, ex)
            y = np.dot(p, ey)
            if -1e-9 <= x < Lx_half - 1e-9 and -1e-9 <= y < Ly_gb - 1e-9:
                grain1.append([x, y])
    grain1 = np.array(grain1, float)
    # Mirror grain1 across x = Lx_half (and shift slightly to avoid overlap at boundary)
    Lx_gb = 2.0 * Lx_half
    grain2 = np.column_stack([Lx_gb - grain1[:, 0], grain1[:, 1]])
    # Remove duplicate atoms right on x=0 or x=Lx_half
    pts_gb = np.vstack([grain1, grain2])
    # Deduplicate closer than 0.5*a_star under PBC
    keep = []
    for idx in range(len(pts_gb)):
        ok = True
        for jdx in keep:
            dx = pts_gb[idx, 0] - pts_gb[jdx, 0]
            dy = pts_gb[idx, 1] - pts_gb[jdx, 1]
            dx -= Lx_gb * round(dx / Lx_gb)
            dy -= Ly_gb * round(dy / Ly_gb)
            if dx * dx + dy * dy < (0.65 * a_star) ** 2:
                ok = False
                break
        if ok:
            keep.append(idx)
    pts_gb = pts_gb[keep]
    R_cut_gb = min(Lx_gb, Ly_gb) * 0.48
    # Optimize both positions and Lx_gb slightly via 2-step relaxation
    res_gb = minimize(
        lj_periodic_energy_and_grad,
        pts_gb.ravel(),
        args=(Lx_gb, Ly_gb, R_cut_gb),
        jac=True,
        method="L-BFGS-B",
        options={"gtol": 1e-9, "ftol": 1e-15, "maxiter": 3000},
    )
    pts_gb_rel = res_gb.x.reshape(-1, 2)
    E_gb_rel = lj_periodic_exact_energy(pts_gb_rel, Lx_gb, Ly_gb, img_range=4, R_cut=45.0)
    dE_gb_rel = E_gb_rel - len(pts_gb_rel) * e_tri
    # Two grain boundaries of length Ly_gb each!
    gamma_gb = dE_gb_rel / (2.0 * Ly_gb)
    results["sigma7_tilt_gb"] = {
        "N": len(pts_gb_rel),
        "Lx": Lx_gb,
        "Ly": Ly_gb,
        "dE_total_two_GBs": dE_gb_rel,
        "gamma_per_unit_length": gamma_gb,
        "gamma_per_a": gamma_gb * a_star,
        "grad_norm": float(np.linalg.norm(res_gb.jac)),
    }

    return results


def compute_3d_baselines():
    """Exact 3D (12,6) LJ lattice energies for FCC, HCP, BCC, SC."""
    def sum_3d_bravais(B, s1=12, s2=6, R_cut=25.0):
        B = np.asarray(B, float)
        det = abs(np.linalg.det(B))
        Binv = np.linalg.inv(B)
        nmax = [int(math.ceil(R_cut * np.linalg.norm(Binv[k]))) + 2 for k in range(3)]
        i = np.arange(-nmax[0], nmax[0] + 1)
        j = np.arange(-nmax[1], nmax[1] + 1)
        k = np.arange(-nmax[2], nmax[2] + 1)
        II, JJ, KK = np.meshgrid(i, j, k, indexing="ij")
        X = II * B[0, 0] + JJ * B[0, 1] + KK * B[0, 2]
        Y = II * B[1, 0] + JJ * B[1, 1] + KK * B[1, 2]
        Z = II * B[2, 0] + JJ * B[2, 1] + KK * B[2, 2]
        R2 = X * X + Y * Y + Z * Z
        mask = (R2 > 1e-12) & (R2 <= R_cut * R_cut)
        rv = R2[mask]
        rv.sort()
        Z1 = float(np.sum(rv[::-1] ** (-0.5 * s1))) + 4.0 * math.pi / (det * (s1 - 3.0) * (R_cut ** (s1 - 3.0)))
        Z2 = float(np.sum(rv[::-1] ** (-0.5 * s2))) + 4.0 * math.pi / (det * (s2 - 3.0) * (R_cut ** (s2 - 3.0)))
        a_star = (Z1 / Z2) ** (1.0 / (s1 - s2))
        e_star = -0.5 * (Z2 * Z2) / Z1
        return {"a_star": a_star, "e_star": e_star, "Z12": Z1, "Z6": Z2}

    # Unit nearest-neighbor bases:
    # SC: identity
    B_sc = np.eye(3)
    # FCC: nn dist = 1 -> cubic side = sqrt(2), basis columns = (1/sqrt(2))*[(0,1,1),(1,0,1),(1,1,0)]
    B_fcc = np.array([[0, 1, 1], [1, 0, 1], [1, 1, 0]], float) / math.sqrt(2.0)
    # BCC: nn dist = 1 -> cubic side = 2/sqrt(3), basis = (1/sqrt(3))*[(-1,1,1),(1,-1,1),(1,1,-1)]
    B_bcc = np.array([[-1, 1, 1], [1, -1, 1], [1, 1, -1]], float) / math.sqrt(3.0)

    res = {
        "SC": sum_3d_bravais(B_sc, R_cut=22.0),
        "BCC": sum_3d_bravais(B_bcc, R_cut=22.0),
        "FCC": sum_3d_bravais(B_fcc, R_cut=22.0),
    }

    # HCP: ideal c/a = sqrt(8/3), 2 atoms per cell: (0,0,0) and (1/2, 1/(2*sqrt(3)), sqrt(2/3))
    B_hcp = np.array([
        [1.0, 0.5, 0.0],
        [0.0, math.sqrt(3.0) / 2.0, 0.0],
        [0.0, 0.0, math.sqrt(8.0 / 3.0)],
    ], float)
    motifs = np.array([[0.0, 0.0, 0.0], [0.5, 1.0 / (2.0 * math.sqrt(3.0)), math.sqrt(2.0 / 3.0)]])
    det = abs(np.linalg.det(B_hcp))
    Binv = np.linalg.inv(B_hcp)
    R_cut = 22.0
    nmax = [int(math.ceil((R_cut + 3.0) * np.linalg.norm(Binv[k]))) + 2 for k in range(3)]
    i = np.arange(-nmax[0], nmax[0] + 1)
    j = np.arange(-nmax[1], nmax[1] + 1)
    k = np.arange(-nmax[2], nmax[2] + 1)
    II, JJ, KK = np.meshgrid(i, j, k, indexing="ij")
    LX = (II * B_hcp[0, 0] + JJ * B_hcp[0, 1] + KK * B_hcp[0, 2]).ravel()
    LY = (II * B_hcp[1, 0] + JJ * B_hcp[1, 1] + KK * B_hcp[1, 2]).ravel()
    LZ = (II * B_hcp[2, 0] + JJ * B_hcp[2, 1] + KK * B_hcp[2, 2]).ravel()
    Z12_tot, Z6_tot = 0.0, 0.0
    for b_idx in range(2):
        dx = LX + motifs[b_idx, 0]
        dy = LY + motifs[b_idx, 1]
        dz = LZ + motifs[b_idx, 2]
        r2 = dx * dx + dy * dy + dz * dz
        mask = (r2 > 1e-12) & (r2 <= R_cut * R_cut)
        rv = r2[mask]
        rv.sort()
        Z12_tot += float(np.sum(rv[::-1] ** (-6.0)))
        Z6_tot += float(np.sum(rv[::-1] ** (-3.0)))
    rho = 2.0 / det
    Z12_hcp = Z12_tot + 4.0 * math.pi * rho / (9.0 * (R_cut ** 9))
    Z6_hcp = Z6_tot + 4.0 * math.pi * rho / (3.0 * (R_cut ** 3))
    a_hcp = (Z12_hcp / Z6_hcp) ** (1.0 / 6.0)
    e_hcp = -0.5 * (Z6_hcp * Z6_hcp) / Z12_hcp
    res["HCP_ideal"] = {"a_star": a_hcp, "e_star": e_hcp, "Z12": Z12_hcp, "Z6": Z6_hcp}
    res["FCC_minus_HCP"] = res["FCC"]["e_star"] - res["HCP_ideal"]["e_star"]
    return res


def main():
    t0 = time.time()
    print("=== 1. Exact 2D Epstein Zeta & A2 vs Z2 Baselines ===")
    b_A2 = [[1.0, 0.0], [0.5, math.sqrt(3.0) / 2.0]]
    b_Z2 = [[1.0, 0.0], [0.0, 1.0]]

    Z_A2_12, _, _ = epstein_zeta_2d_direct(b_A2, 12, R_cut=150.0)
    Z_A2_6, _, _ = epstein_zeta_2d_direct(b_A2, 6, R_cut=150.0)
    Z_A2_12_ex = exact_Z_A2_analytic(6)
    Z_A2_6_ex = exact_Z_A2_analytic(3)

    Z_Z2_12, _, _ = epstein_zeta_2d_direct(b_Z2, 12, R_cut=150.0)
    Z_Z2_6, _, _ = epstein_zeta_2d_direct(b_Z2, 6, R_cut=150.0)
    Z_Z2_12_ex = exact_Z_Z2_analytic(6)
    Z_Z2_6_ex = exact_Z_Z2_analytic(3)

    a_tri = (Z_A2_12_ex / Z_A2_6_ex) ** (1.0 / 6.0)
    e_tri = -0.5 * (Z_A2_6_ex ** 2) / Z_A2_12_ex
    rho_tri = 1.0 / (a_tri * a_tri * math.sqrt(3.0) / 2.0)

    a_sq = (Z_Z2_12_ex / Z_Z2_6_ex) ** (1.0 / 6.0)
    e_sq = -0.5 * (Z_Z2_6_ex ** 2) / Z_Z2_12_ex
    rho_sq = 1.0 / (a_sq * a_sq)

    print(f"Z_A2(12) direct={Z_A2_12:.14f}, analytic={Z_A2_12_ex:.14f}, diff={abs(Z_A2_12-Z_A2_12_ex):.2e}")
    print(f"Z_A2(6)  direct={Z_A2_6:.14f}, analytic={Z_A2_6_ex:.14f}, diff={abs(Z_A2_6-Z_A2_6_ex):.2e}")
    print(f"A2: a* = {a_tri:.14f}, e_tri = {e_tri:.14f}, rho* = {rho_tri:.12f}")
    print(f"Z2: a* = {a_sq:.14f}, e_sq  = {e_sq:.14f}, gap(Z2 - A2) = {e_sq - e_tri:.14f}")

    print("\n=== 2. Competing 2D Periodic Tilings ===")
    # Honeycomb: lattice vectors sqrt(3)*a*(1,0) and sqrt(3)*a*(1/2, sqrt(3)/2), 2 atoms at (0,0) and (0,1)
    # Actually nearest-neighbor distance = 1:
    # A2 with spacing sqrt(3), motifs (0,0) and (0, 1) -> check distances:
    # b1 = (sqrt(3), 0), b2 = (sqrt(3)/2, 1.5), motif = (0,0), (sqrt(3)/2, 0.5)
    hc_b = [[math.sqrt(3.0), 0.0], [math.sqrt(3.0) / 2.0, 1.5]]
    hc_m = [[0.0, 0.0], [math.sqrt(3.0) / 2.0, 0.5]]
    a_hc, e_hc, Z12_hc, Z6_hc, rho_hc = multi_basis_energy_2d(hc_b, hc_m)

    # Kagome: lattice 2*A2, 3 atoms at (0,0), (1,0), (0.5, sqrt(3)/2)
    kag_b = [[2.0, 0.0], [1.0, math.sqrt(3.0)]]
    kag_m = [[0.0, 0.0], [1.0, 0.0], [0.5, math.sqrt(3.0) / 2.0]]
    a_kag, e_kag, Z12_kag, Z6_kag, rho_kag = multi_basis_energy_2d(kag_b, kag_m)

    # Elongated triangular (3^3.4^2): alternating rows of triangles and squares (coord 5!)
    # b1 = (1, 0), b2 = (0.5, 1 + sqrt(3)/2), 2 atoms at (0,0) and (0, 1)
    et_b = [[1.0, 0.0], [0.5, 1.0 + math.sqrt(3.0) / 2.0]]
    et_m = [[0.0, 0.0], [0.0, 1.0]]
    a_et, e_et, Z12_et, Z6_et, rho_et = multi_basis_energy_2d(et_b, et_m)

    # Snub square (3^2.4.3.4): Archimedean 5-coord tiling, square unit cell of side L = 1 + sqrt(3) ... wait:
    # Standard snub square: side length s = sqrt(2 + sqrt(3)) = (sqrt(6)+sqrt(2))/2, 4 atoms per square cell
    # Coordinates of 4 atoms in square of side L = sqrt(2+sqrt(3)):
    # Place tilted square of side 1 centered at (L/2, L/2) rotated by 15 deg? Let's verify exact distances = 1!
    c15 = math.cos(math.radians(15.0))
    s15 = math.sin(math.radians(15.0))
    L_ss = c15 + s15 + 0.0  # wait: let's construct via square of side 1 rotated by 15 deg:
    # Vector from (0,0) to (c15, s15) has length 1.
    # Four vertices of tilted square of side 1:
    # p0=(0,0), p1=(c15, s15), p2=(c15-s15, s15+c15), p3=(-s15, c15).
    # Distance from p1 to (L,0)+p3 = (L-s15-c15, c15-s15): want norm=1 and angle 60 deg with p1-p2!
    # Check: c15 = (sqrt(6)+sqrt(2))/4, s15 = (sqrt(6)-sqrt(2))/4.
    # Let L = (sqrt(6)+sqrt(2))/2 = 2*c15? Wait: L = 1/sqrt(2) * (1 + sqrt(3)) = (sqrt(6)+sqrt(2))/2 = 1.93185165...
    # Check distance between p1=(c15,s15) and p3+(L,0)=(L-s15,c15):
    # dx = L - s15 - c15 = 2*c15 - s15 - c15 = c15 - s15 = sqrt(2)/2
    # dy = c15 - s15 = sqrt(2)/2 => dx^2+dy^2 = 1! YES!!
    L_ss = 2.0 * c15
    ss_b = [[L_ss, 0.0], [0.0, L_ss]]
    ss_m = [[0.0, 0.0], [c15, s15], [c15 - s15, c15 + s15], [-s15, c15]]
    a_ss, e_ss, Z12_ss, Z6_ss, rho_ss = multi_basis_energy_2d(ss_b, ss_m)

    # 1D infinite chain in 2D: Z_1D(s) = 2*zeta(s)
    Z12_1d = 2.0 * (math.pi ** 12 / 638512875.0 * 691.0)  # compute directly
    n_1d = np.arange(100000, 0, -1, dtype=np.float64)
    Z12_1d = 2.0 * float(np.sum(n_1d ** (-12.0)))
    Z6_1d = 2.0 * float(np.sum(n_1d ** (-6.0)))
    a_1d = (Z12_1d / Z6_1d) ** (1.0 / 6.0)
    e_1d = -0.5 * (Z6_1d ** 2) / Z12_1d

    competitors = {
        "triangular_A2": {"coord": 6, "a_star": a_tri, "e_star": e_tri, "gap_to_A2": 0.0, "rho_star": rho_tri, "Z12": Z_A2_12_ex, "Z6": Z_A2_6_ex},
        "snub_square_32434": {"coord": 5, "a_star": a_ss, "e_star": e_ss, "gap_to_A2": e_ss - e_tri, "rho_star": rho_ss, "Z12": Z12_ss, "Z6": Z6_ss},
        "elongated_tri_3342": {"coord": 5, "a_star": a_et, "e_star": e_et, "gap_to_A2": e_et - e_tri, "rho_star": rho_et, "Z12": Z12_et, "Z6": Z6_et},
        "square_Z2": {"coord": 4, "a_star": a_sq, "e_star": e_sq, "gap_to_A2": e_sq - e_tri, "rho_star": rho_sq, "Z12": Z_Z2_12_ex, "Z6": Z_Z2_6_ex},
        "kagome": {"coord": 4, "a_star": a_kag, "e_star": e_kag, "gap_to_A2": e_kag - e_tri, "rho_star": rho_kag, "Z12": Z12_kag, "Z6": Z6_kag},
        "honeycomb": {"coord": 3, "a_star": a_hc, "e_star": e_hc, "gap_to_A2": e_hc - e_tri, "rho_star": rho_hc, "Z12": Z12_hc, "Z6": Z6_hc},
        "chain_1D": {"coord": 2, "a_star": a_1d, "e_star": e_1d, "gap_to_A2": e_1d - e_tri, "rho_star": 0.0, "Z12": Z12_1d, "Z6": Z6_1d},
    }
    for name, d in competitors.items():
        print(f"  {name:20s} (z={d['coord']}): a*={d['a_star']:.6f}, e*={d['e_star']:.8f}, delta_e={d['gap_to_A2']:+.8f}, rho*={d['rho_star']:.6f}")

    # Rhombic path from 60 deg (A2) to 90 deg (Z2)
    rhombic_path = []
    for deg in [60, 65, 70, 75, 80, 85, 90]:
        rad = math.radians(deg)
        b_rh = [[1.0, 0.0], [math.cos(rad), math.sin(rad)]]
        Z12_r, _, _ = epstein_zeta_2d_direct(b_rh, 12, R_cut=80.0)
        Z6_r, _, _ = epstein_zeta_2d_direct(b_rh, 6, R_cut=80.0)
        e_r = -0.5 * (Z6_r ** 2) / Z12_r
        a_r = (Z12_r / Z6_r) ** (1.0 / 6.0)
        rhombic_path.append({"angle_deg": deg, "a_star": a_r, "e_star": e_r, "gap_to_A2": e_r - e_tri})

    print("\n=== 3. Shell-by-Shell A2 Energy Decomposition ===")
    shells = shells_A2(a_tri, R_max=6.0)
    for row in shells[:12]:
        rem = e_tri - row["cum_energy"]
        print(f"  q={row['q_int']:2d}, r/a={row['r_over_a']:.4f}, r={row['r']:.5f}, mult={row['multiplicity']:2d}, "
              f"V(r)={row['V_r']:+.8f}, 0.5*m*V={row['half_mult_V']:+.8f}, cum={row['cum_energy']:.8f}, tail={rem:+.8f}")

    print("\n=== 4. Relaxed 2D Topological Defects ===")
    defects = compute_defects(a_tri, e_tri)
    for name, d in defects.items():
        print(f"  {name}: {d}")

    print("\n=== 5. (2m, m) Lennard-Jones Exponent Sweep ===")
    exp_sweep = []
    for m in [3, 4, 5, 6, 7, 8, 10, 12, 16, 20, 30]:
        Z_A2_2m = exact_Z_A2_analytic(m)
        Z_A2_m = exact_Z_A2_analytic(m // 2) if m % 2 == 0 else epstein_zeta_2d_direct(b_A2, m, R_cut=150.0)[0]
        if m == 3:
            Z_A2_m, _, _ = epstein_zeta_2d_direct(b_A2, 3, R_cut=200.0)
            Z_A2_2m = exact_Z_A2_analytic(3)
        Z_Z2_2m = exact_Z_Z2_analytic(m)
        Z_Z2_m = exact_Z_Z2_analytic(m // 2) if m % 2 == 0 else epstein_zeta_2d_direct(b_Z2, m, R_cut=150.0)[0]
        if m == 3:
            Z_Z2_m, _, _ = epstein_zeta_2d_direct(b_Z2, 3, R_cut=200.0)
            Z_Z2_2m = exact_Z_Z2_analytic(3)
        am = (Z_A2_2m / Z_A2_m) ** (1.0 / m)
        em = -0.5 * (Z_A2_m ** 2) / Z_A2_2m
        esq_m = -0.5 * (Z_Z2_m ** 2) / Z_Z2_2m
        # Tail energy beyond first shell (r > a*)
        nn_energy = 3.0 * (am ** (-2 * m) - 2.0 * (am ** (-m)))
        tail_energy = em - nn_energy
        r_infl = ((2.0 * m + 1.0) / (m + 1.0)) ** (1.0 / m)
        v_2nd = (math.sqrt(3.0) * am) ** (-2 * m) - 2.0 * ((math.sqrt(3.0) * am) ** (-m))
        row = {
            "m": m,
            "2m": 2 * m,
            "a_star": am,
            "e_tri": em,
            "e_sq": esq_m,
            "gap_sq_tri": esq_m - em,
            "nn_energy": nn_energy,
            "tail_energy": tail_energy,
            "tail_abs_frac": abs(tail_energy / em),
            "V_2nd_shell": v_2nd,
            "r_inflection": r_infl,
            "V_pp_at_1": 2.0 * m * m,
        }
        exp_sweep.append(row)
        print(f"  ({2*m:2d},{m:2d}): a*={am:.6f}, e_tri={em:.8f}, tail={tail_energy:+.8f} ({100*row['tail_abs_frac']:5.2f}%), "
              f"|V(sqrt3 a*)|={abs(v_2nd):.3e}, r_infl={r_infl:.4f}, gap_sq={esq_m-em:+.6f}")

    print("\n=== 6. 3D Untruncated (12,6) LJ Baselines ===")
    res_3d = compute_3d_baselines()
    for name, d in res_3d.items():
        print(f"  3D {name}: {d}")

    out = {
        "2D_A2_exact": {
            "Z12": Z_A2_12_ex,
            "Z6": Z_A2_6_ex,
            "a_star": a_tri,
            "e_tri": e_tri,
            "rho_star": rho_tri,
        },
        "competitors_2D": competitors,
        "rhombic_path": rhombic_path,
        "shells_A2": shells[:20],
        "defects_2D": defects,
        "exponent_sweep": exp_sweep,
        "baselines_3D": res_3d,
        "elapsed_sec": time.time() - t0,
    }
    out_path = os.path.join(OUT_DIR, "01_baselines_and_defects.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
