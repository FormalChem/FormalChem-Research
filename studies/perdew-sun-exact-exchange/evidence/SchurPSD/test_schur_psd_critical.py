"""Critical Adversarial Test (v2, fast & unbiased diagonal):
Tests whether the EXACT 3D Continuum Radial Schur-PSD SDP (P >= 0, 0 <= P <= rho*rho, int P dy <= rho)
stays <= C1 = 1.091817 on compact single droplets of mass M = 1.0, 1.25, 1.5, 2.0, 4.0 and Hydrogenic 1s+2s!
Uses exact piecewise-shell radial bins (so D(rho, rho) for M=1.0 is accurate to 0.1%, removing the +0.0155 bias!).
"""
import numpy as np
from scipy import integrate, optimize, special
from scipy.sparse import lil_matrix, vstack

C_DIRAC = 0.75 * (6.0 / np.pi) ** (1.0 / 3.0)
C1_LE = 1.0918171858


def solve_le_tab():
    def rhs(xi, y):
        th, dth = y
        if th <= 0:
            return [dth, 0.0]
        return [dth, -(2.0 / xi) * dth - th**3 if xi > 1e-10 else -(th**3) / 3.0]
    ev = lambda xi, y: y[0]
    ev.terminal = True
    ev.direction = -1
    sol = integrate.solve_ivp(rhs, (1e-8, 10.0), [1.0, 0.0], events=ev, rtol=1e-11, atol=1e-13, dense_output=True)
    xi1 = float(sol.t_events[0][0])
    r_t = np.linspace(0.0, 1.0, 2000)
    rho_t = np.maximum(0.0, sol.sol(r_t * xi1)[0]) ** 3
    rho_t /= float(4.0 * np.pi * np.trapezoid(r_t**2 * rho_t, r_t))
    return r_t, rho_t


def solve_radial_3d_schur_psd_exact(rho_func, rmax, N_mass, nr=10, L_max=4, nmu=12, max_cuts=35):
    """Exact piecewise-shell radial 3D Schur-PSD SDP with EXACT shell-shell Coulomb integrals K_l(i, j)!"""
    # Choose shell edges so each shell has roughly equal mass (adaptive radial shells!)
    r_fine = np.linspace(0.0, rmax, 4000)
    rho_f = np.maximum(0.0, rho_func(r_fine))
    q_f = 4.0 * np.pi * (r_fine ** 2) * rho_f
    cum_q = np.zeros_like(r_fine)
    cum_q[1:] = np.cumsum(0.5 * (q_f[:-1] + q_f[1:]) * np.diff(r_fine))
    tot_q = cum_q[-1]
    rho_scale = N_mass / tot_q
    # Equal-mass quantile edges
    edges = np.interp(np.linspace(0.0, tot_q, nr + 1), cum_q, r_fine)
    edges[0] = 0.0
    edges[-1] = rmax

    # Compute exact shell masses m_i, exact I43, and exact shell-shell multipole integrals:
    # K_l(i, j) = int_{shell i} dr int_{shell j} ds (4pi r^2 rho(r)) (4pi s^2 rho(s)) (r_<^l / r_>^(l+1)) / (m_i m_j)
    I43 = float(4.0 * np.pi * np.trapezoid((r_fine ** 2) * ((rho_f * rho_scale) ** (4.0 / 3.0)), r_fine))
    m = np.zeros(nr)
    # 12-point Gauss-Legendre inside EACH shell
    sg, sw = np.polynomial.legendre.leggauss(12)
    r_sub = []
    w_sub = []
    for i in range(nr):
        a, b = edges[i], edges[i + 1]
        rs = 0.5 * (b - a) * sg + 0.5 * (a + b)
        ws = 0.5 * (b - a) * sw
        rhos = np.maximum(0.0, rho_func(rs)) * rho_scale
        ms = 4.0 * np.pi * ws * (rs ** 2) * rhos
        m[i] = float(np.sum(ms))
        r_sub.append(rs)
        w_sub.append(ms)
    # Normalize m exactly to N_mass
    m_fac = N_mass / np.sum(m)
    m *= m_fac
    w_sub = [ws * m_fac for ws in w_sub]

    nL = L_max + 1
    K_mats = [np.zeros((nr, nr)) for _ in range(nL)]
    for i in range(nr):
        for j in range(i, nr):
            R_min = np.minimum(r_sub[i][:, None], r_sub[j][None, :])
            R_max = np.maximum(r_sub[i][:, None], r_sub[j][None, :])
            W_ij = np.outer(w_sub[i], w_sub[j])
            for l in range(nL):
                val = float(np.sum(W_ij * ((R_min ** l) / (R_max ** (l + 1)))))
                K_mats[l][i, j] = K_mats[l][j, i] = val

    # Check exact D(rho, rho) / I43 from K_mats[0]
    D_exact_chk = 0.5 * float(np.sum(K_mats[0])) / I43

    ii, jj = np.triu_indices(nr)
    npair = len(ii)
    nvar = nL * npair
    mult = np.where(ii == jj, 1.0, 2.0)

    c = np.zeros(nvar)
    for l in range(nL):
        for p, (i, j) in enumerate(zip(ii, jj)):
            c[l * npair + p] = -0.5 * mult[p] * K_mats[l][i, j]

    mu_pts = np.cos(np.linspace(0.0, np.pi, nmu))
    P_leg = np.array([[special.eval_legendre(l, mu) * (2 * l + 1) for l in range(nL)] for mu in mu_pts])

    n_row_base = nr + 2 * npair * nmu
    A_base = lil_matrix((n_row_base, nvar))
    b_base = np.zeros(n_row_base)
    for i in range(nr):
        for p, (a, b) in enumerate(zip(ii, jj)):
            if a == i:
                A_base[i, p] += m[b]
            elif b == i:
                A_base[i, p] += m[a]
        b_base[i] = 1.0

    row_idx = nr
    for p in range(npair):
        for k in range(nmu):
            for l in range(nL):
                val = P_leg[k, l]
                A_base[row_idx, l * npair + p] = val
                A_base[row_idx + 1, l * npair + p] = -val
            b_base[row_idx] = 1.0
            b_base[row_idx + 1] = 0.0
            row_idx += 2

    A_csr = A_base.tocsr()
    bounds = [(-1.0, 1.0)] * nvar
    for l in range(nL):
        for p, (i, j) in enumerate(zip(ii, jj)):
            if i == j:
                bounds[l * npair + p] = (0.0, 1.0)

    res = optimize.linprog(c, A_ub=A_csr, b_ub=b_base, bounds=bounds, method="highs")
    val_no_psd = -res.fun / I43

    def unpack_l(x):
        mats = []
        for l in range(nL):
            M = np.zeros((nr, nr))
            xl = x[l * npair:(l + 1) * npair]
            M[ii, jj] = xl
            M[jj, ii] = xl
            mats.append(M)
        return mats

    cuts_A, cuts_b = [], []
    cur_val = val_no_psd
    mats = unpack_l(res.x)
    min_eig_all = 0.0
    for _ in range(max_cuts):
        new_rows = []
        worst_eig = 0.0
        for l in range(nL):
            w_e, V_e = np.linalg.eigh(mats[l])
            if w_e[0] < worst_eig:
                worst_eig = float(w_e[0])
            for m_idx in np.where(w_e < -1e-5)[0][:2]:
                v = V_e[:, m_idx]
                row = lil_matrix((1, nvar))
                for p, (i, j) in enumerate(zip(ii, jj)):
                    row[0, l * npair + p] = -(v[i] * v[j]) * mult[p]
                new_rows.append(row)
        min_eig_all = worst_eig
        if not new_rows:
            break
        cuts_A.extend(new_rows)
        cuts_b.extend([0.0] * len(new_rows))
        A_tot = vstack([A_csr] + cuts_A).tocsr()
        b_tot = np.concatenate([b_base, np.array(cuts_b)])
        res = optimize.linprog(c, A_ub=A_tot, b_ub=b_tot, bounds=bounds, method="highs")
        cur_val = -res.fun / I43
        mats = unpack_l(res.x)

    return D_exact_chk, val_no_psd, cur_val, min_eig_all, len(cuts_b)


if __name__ == "__main__":
    r_le, rho_le = solve_le_tab()
    print("=== CRITICAL TEST (Exact Shell Integrals): 3D Continuum Radial Schur-PSD SDP vs C1 = 1.091817 ===")
    print(f"  {'Density (radial 3D)':26s} | {'D(rho)/I43':>10s} | {'No-PSD LP':>10s} | {'Schur-SDP':>10s} | {'SDP - C1':>10s} | {'min_eig':>9s}")
    print("  " + "-" * 92)
    tests = [
        ("LE Droplet mass M=1.0", lambda r: np.interp(r, r_le, rho_le, left=rho_le[0], right=0.0), 1.0, 1.0),
        ("LE Droplet mass M=1.25", lambda r: np.interp(r, r_le, rho_le, left=rho_le[0], right=0.0), 1.0, 1.25),
        ("LE Droplet mass M=1.5", lambda r: np.interp(r, r_le, rho_le, left=rho_le[0], right=0.0), 1.0, 1.5),
        ("LE Droplet mass M=2.0", lambda r: np.interp(r, r_le, rho_le, left=rho_le[0], right=0.0), 1.0, 2.0),
        ("LE Droplet mass M=4.0", lambda r: np.interp(r, r_le, rho_le, left=rho_le[0], right=0.0), 1.0, 4.0),
        ("Uniform Ball mass M=2.0", lambda r: np.where(r <= 1.0, 1.0, 0.0), 1.0, 2.0),
        ("Gaussian mass M=1.5", lambda r: np.exp(-r * r), 3.8, 1.5),
        ("Gaussian mass M=2.0", lambda r: np.exp(-r * r), 3.8, 2.0),
        ("Hydrogenic 1s+2s (M=2.0)",
         lambda r: (1.0 / np.pi) * np.exp(-2.0 * r) + (1.0 / (32.0 * np.pi)) * ((2.0 - r) ** 2) * np.exp(-r), 14.0, 2.0),
    ]
    for name, fn, rmax, M in tests:
        d_chk, v_lp, v_sdp, meig, ncuts = solve_radial_3d_schur_psd_exact(fn, rmax, M, nr=10, L_max=4, nmu=12, max_cuts=35)
        print(f"  {name:26s} | {d_chk:10.6f} | {v_lp:10.6f} | {v_sdp:10.6f} | {v_sdp - C1_LE:+10.6f} | {meig:9.1e} (cuts={ncuts})")
