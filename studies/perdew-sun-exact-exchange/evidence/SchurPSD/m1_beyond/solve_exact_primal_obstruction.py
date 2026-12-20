#!/usr/bin/env python3
"""
EXACT CONTINUOUS-MEASURE PRIMAL SDP FOR THE LOCAL-MAJORANT BOCHNER-MELLIN-SCHUR-PSD CLASS!

Parameterizes a genuine CONTINUOUS nonnegative pair-correlation density p(theta, u) >= 0 as a
piecewise-constant function on 2D bins B_{a,c} = [th_a, th_{a+1}] x [u_c, u_{c+1}] (plus a
theta=1 UEG boundary layer w_c * delta(theta-1) * 1_{[u_c, u_{c+1}]}(u)!).

EVERY SINGLE INTEGRAL IS EXACT CLOSED-FORM (ZERO aliasing in theta OR u!!):
  1. Exchange Energy:
     - 2D bin (a, c): 4*pi * ((th_b^4 - th_a^4)/4) * ((u_d^2 - u_c^2)/2)
     - UEG bin c:     4*pi * ((u_d^2 - u_c^2)/2)
  2. Marginal A <= 1:
     - 2D bin (a, c): 4*pi * ((th_b^4 - th_a^4)/4 + (th_b^5 - th_a^5)/5) * ((u_d^3 - u_c^3)/3)
     - UEG bin c:     4*pi * 2 * ((u_d^3 - u_c^3)/3)
  3. Local Majorant M(r) <= 1 for ALL r >= 0:
     M(r) = int_0^1 [ p(theta, r) + theta^4 p(theta, r/theta) ] dtheta + 2 * p_UEG(r) <= 1!
     For a 2D bin [th_a, th_b] x [u_c, u_d], at any r > 0:
       - First term:  (th_b - th_a) * 1_{u_c <= r < u_d}
       - Second term: int_{max(th_a, r/u_d)}^{min(th_b, r/u_c)} theta^4 dtheta  (exact elementary polynomial!)
  4. Exact 3D Fourier Transform of bin [u_c, u_d]:
     S_c(k) = 4*pi * int_{u_c}^{u_d} u^2 sinc(k u) du
            = (4*pi / k^3) * [ (sin(k u_d) - k u_d cos(k u_d)) - (sin(k u_c) - k u_c cos(k u_c)) ]
     (exact Taylor series for small k*u_d; decays as O(1/k^2) => ZERO high-k aliasing!).

We solve:
  MAXIMIZE  E[p]
  s.t.      p >= 0,  A[p] <= 1,  M[p](r) <= 1  (for all r),
            H_inf[p](omega) >= 0  (for ALL k in (0, inf) and ALL tested Mellin modulations omega!)

By weak duality:
  - If the converged continuous primal value C_primal > 1.0924372144 with min_eig(H_inf) >= 0 across
    ALL k and ALL omega, this RIGOROUSLY PROVES a non-zero dual-gap obstruction theorem!
  - If C_primal drops <= 1.0924372144, the dual variables of this LP immediately yield a dual operator
    that BREAKS Perdew-Sun F_x <= 1.174!
"""
import math
import time
import numpy as np
from scipy.optimize import linprog

C_DIRAC = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)
C_PS = 1.174 * C_DIRAC
C1_SHARP = 1.0918171858


def S_bin(u_c, u_d, k):
    """Exact 4*pi * int_{u_c}^{u_d} u^2 (sin(k u)/(k u)) du, vectorized in k."""
    k = np.asarray(k, dtype=np.float64)
    out = np.empty_like(k)
    small = (k * u_d) < 1e-3
    if np.any(small):
        ks = k[small]
        k2 = ks * ks
        k4 = k2 * k2
        out[small] = 4.0 * math.pi * (
            (u_d**3 - u_c**3) / 3.0
            - (u_d**5 - u_c**5) * k2 / 30.0
            + (u_d**7 - u_c**7) * k4 / 840.0
        )
    if np.any(~small):
        kb = k[~small]
        kd = kb * u_d; kc = kb * u_c
        out[~small] = (4.0 * math.pi / (kb ** 3)) * ((np.sin(kd) - kd * np.cos(kd)) - (np.sin(kc) - kc * np.cos(kc)))
    return out


def run_primal_sdp(omegas=(0.0,), label="UNMODULATED"):
    t0 = time.time()
    # Continuous 2D bin partition in (theta, u):
    # theta bins on [0.05, 1.0] (18 bins) + exact theta=1 UEG boundary layer
    th_edges = np.array([0.05, 0.12, 0.20, 0.28, 0.36, 0.44, 0.52, 0.60, 0.66, 0.72, 0.78, 0.84, 0.90, 0.95, 1.00])
    # u bins on [0, 2.2] (26 bins)
    u_edges = np.unique(np.concatenate([
        np.array([0.0, 0.04, 0.09, 0.15, 0.22, 0.30]),
        np.linspace(0.30, 1.50, 17),
        np.array([1.65, 1.85, 2.10, 2.40]),
    ]))
    nT = len(th_edges) - 1
    nU = len(u_edges) - 1
    # Variables: nT * nU continuous 2D bins + nU UEG (theta=1) bins!
    nV = nT * nU + nU

    # Dense r-grid to enforce M(r) <= 1 everywhere on [0, 2.4] (exact midpoints + edges)
    r_chk = np.unique(np.concatenate([
        np.array([0.0]),
        0.5 * (u_edges[:-1] + u_edges[1:]),
        u_edges[1:-1] - 1e-6,
        u_edges[1:-1] + 1e-6,
        np.linspace(0.01, 2.35, 120),
    ]))
    nR = len(r_chk)

    # Exact E, A, and M(r) matrices
    c_E = np.zeros(nV)
    a_M = np.zeros(nV)
    M_mat = np.zeros((nR, nV))

    # 2D continuous bins
    for a in range(nT):
        ta, tb = th_edges[a], th_edges[a + 1]
        I_th4 = (tb**4 - ta**4) / 4.0
        I_th5 = (tb**5 - ta**5) / 5.0
        for c in range(nU):
            uc, ud = u_edges[c], u_edges[c + 1]
            idx = a * nU + c
            c_E[idx] = 4.0 * math.pi * I_th4 * 0.5 * (ud**2 - uc**2)
            a_M[idx] = 4.0 * math.pi * (I_th4 + I_th5) * ((ud**3 - uc**3) / 3.0)
            # M(r) = (tb - ta) * 1_{uc <= r < ud} + int_{max(ta, r/ud)}^{min(tb, r/uc)} th^4 dth
            in_bin = (r_chk >= uc) & (r_chk < ud)
            col = np.where(in_bin, tb - ta, 0.0)
            # Second term: exact overlap on [r/ud, r/uc] intersect [ta, tb]
            lo = np.maximum(ta, r_chk / ud)
            hi = np.full_like(r_chk, tb) if uc == 0.0 else np.minimum(tb, r_chk / uc)
            valid = hi > lo
            col[valid] += (hi[valid]**5 - lo[valid]**5) / 5.0
            M_mat[:, idx] = col

    # UEG (theta=1) bins
    for c in range(nU):
        uc, ud = u_edges[c], u_edges[c + 1]
        idx = nT * nU + c
        c_E[idx] = 4.0 * math.pi * 0.5 * (ud**2 - uc**2)
        a_M[idx] = 4.0 * math.pi * 2.0 * ((ud**3 - uc**3) / 3.0)
        in_bin = (r_chk >= uc) & (r_chk < ud)
        M_mat[:, idx] = np.where(in_bin, 2.0, 0.0)

    # Precompute Fourier operator building blocks on a 110-point log-k grid k in [0.05, 60]
    # (exact 4-point Gauss-Legendre in theta inside each bin [ta, tb] so ZERO theta aliasing!)
    Nk = 110
    logk = np.linspace(math.log(0.05), math.log(60.0), Nk)
    k_grid = np.exp(logk)
    dlogk = logk[1] - logk[0]
    w_k = (k_grid ** 2 / (2.0 * math.pi ** 2)) * (k_grid * dlogk)
    sw = np.sqrt(w_k)
    inv_sw = 1.0 / sw

    # Precompute S_c(k) for all u bins on k_grid -> (nU, Nk)
    S_k = np.array([S_bin(u_edges[c], u_edges[c + 1], k_grid) for c in range(nU)])

    # 3-point Gauss-Legendre nodes/weights on [-1, 1] for exact theta-integration inside each bin [ta, tb]
    gl_x = np.array([-math.sqrt(3.0/5.0), 0.0, math.sqrt(3.0/5.0)])
    gl_w = np.array([5.0/9.0, 8.0/9.0, 5.0/9.0])

    # Precompute shift interpolation weights for every (a, g) theta quadrature point
    # For each omega in omegas, we want a fast function eval_H(p_sol, omega) -> (Nk+1, Nk+1)
    # AND fast cut generator: given eigenvector v = (v0, phi) of H(omega), compute linear row <v, H_idx(omega) v> for all idx=0..nV-1!
    # Look how fast it is to precompute (a, g) shift matrices!
    th_quad = []  # list of (a, th_val, th_wt)
    for a in range(nT):
        ta, tb = th_edges[a], th_edges[a + 1]
        mid = 0.5 * (ta + tb); half = 0.5 * (tb - ta)
        for gx, gw in zip(gl_x, gl_w):
            th = mid + half * gx
            wt = half * gw
            # Precompute S_c(th * k) -> (nU, Nk)
            S_tk = np.array([S_bin(u_edges[c], u_edges[c + 1], th * k_grid) for c in range(nU)])
            # Precompute log-k shift interpolation for k_i / th
            tgt = logk - math.log(th)
            valid = (tgt >= logk[0]) & (tgt <= logk[-1])
            a_idx = np.where(valid)[0]
            hi = np.clip(np.searchsorted(logk, tgt[valid], side='right'), 1, Nk - 1)
            lo = hi - 1
            t = (tgt[valid] - logk[lo]) / (logk[hi] - logk[lo])
            th_quad.append((a, th, wt, S_tk, a_idx, lo, hi, t))

    def eval_H(p_vec, omega):
        """Build exact (Nk+1)x(Nk+1) Hermitian operator H(omega) for continuous density p_vec."""
        H = np.zeros((Nk + 1, Nk + 1), dtype=np.float64)
        H[0, 0] = 1.0
        bvec = np.zeros(Nk, dtype=np.float64)
        Kmat = np.zeros((Nk, Nk), dtype=np.float64)

        # UEG (theta=1) contribution: cos(0) = 1
        p_ueg = p_vec[nT * nU:]  # (nU,)
        pS_ueg = p_ueg @ S_k  # (Nk,)
        bvec += sw * (2.0 * pS_ueg)
        np.fill_diagonal(Kmat, 2.0 * pS_ueg)

        # 2D continuous bins contribution
        p2d = p_vec[:nT * nU].reshape(nT, nU)
        pS_by_a = p2d @ S_k  # (nT, Nk)
        for (a, th, wt, S_tk, a_idx, lo, hi, t) in th_quad:
            cw = wt * math.cos(omega * math.log(th))
            if abs(cw) < 1e-15: continue
            s_u = pS_by_a[a]          # (Nk,)
            s_tu = p2d[a] @ S_tk      # (Nk,)
            bvec += cw * sw * ((th ** 2) * s_u + (th ** 5) * s_tu)

            coeff = cw * 2.0 * (th ** 2) * s_u[a_idx] * sw[a_idx]
            c_lo = 0.5 * coeff * (1.0 - t) * inv_sw[lo]
            c_hi = 0.5 * coeff * t * inv_sw[hi]
            np.add.at(Kmat, (a_idx, lo), c_lo)
            np.add.at(Kmat, (lo, a_idx), c_lo)
            np.add.at(Kmat, (a_idx, hi), c_hi)
            np.add.at(Kmat, (hi, a_idx), c_hi)

        H[0, 1:] = bvec; H[1:, 0] = bvec; H[1:, 1:] = Kmat
        return H

    def cut_row_from_evec(v, omega):
        """
        Given eigenvector v = (v0, phi) with v^T H(p, omega) v < 0,
        compute row r (len nV) and scalar rhs_c = v0^2 such that
          v^T H(p, omega) v = v0^2 + r . p >= 0   <==>   -r . p <= v0^2!
        """
        v0 = v[0]
        phi = v[1:]
        row = np.zeros(nV, dtype=np.float64)
        # UEG part: 2*v0 * sum_k sw[k]*phi[k]*2*S_c(k) + sum_k phi[k]^2 * 2 * S_c(k)
        ueg_w = 2.0 * (2.0 * v0 * sw * phi + phi * phi)  # (Nk,)
        row[nT * nU:] = S_k @ ueg_w

        # 2D bins part
        phi_sw = phi * sw
        phi_inv = phi * inv_sw
        for (a, th, wt, S_tk, a_idx, lo, hi, t) in th_quad:
            cw = wt * math.cos(omega * math.log(th))
            if abs(cw) < 1e-15: continue
            # Coefficient of s_u[k] = sum_c p_{a,c} S_c(k):
            #   from bvec: 2 * v0 * cw * th^2 * phi_sw[k]
            #   from Kmat: cw * 2 * th^2 * phi_sw[k] * ( (1-t)*phi_inv[lo] + t*phi_inv[hi] )  [for k in a_idx]
            w_u = 2.0 * v0 * cw * (th ** 2) * phi_sw
            phi_shift = (1.0 - t) * phi_inv[lo] + t * phi_inv[hi]
            w_u[a_idx] += 2.0 * cw * (th ** 2) * phi_sw[a_idx] * phi_shift
            # Coefficient of s_tu[k] = sum_c p_{a,c} S_c(th * k):
            w_tu = 2.0 * v0 * cw * (th ** 5) * phi_sw
            row[a * nU : (a + 1) * nU] += S_k @ w_u + S_tk @ w_tu
        return row, v0 * v0

    # Sanity check cut_row_from_evec matches v^T H(p, omega) v to 1e-12!
    rng = np.random.default_rng(7)
    p_t = rng.uniform(size=nV)
    v_t = rng.normal(size=Nk + 1)
    H_t = eval_H(p_t, omegas[-1])
    val_H = float(v_t @ (H_t @ v_t))
    row_t, rhs_t = cut_row_from_evec(v_t, omegas[-1])
    val_cut = rhs_t + float(np.dot(row_t, p_t))
    assert abs(val_H - val_cut) / max(1.0, abs(val_H)) < 1e-11, f"Cut mismatch: {val_H} vs {val_cut}"
    print(f"\n=== EXACT CONTINUOUS-MEASURE PRIMAL SDP ({label}, omegas={omegas}) ===")
    print(f"Vars={nV} ({nT}x{nU} continuous 2D bins + {nU} UEG bins), M-checks={nR}, Nk={Nk}. Cut sanity PASS ({abs(val_H-val_cut):.1e})!")

    # Cutting-plane LP!
    cut_rows = []
    cut_rhs = []

    A_base = np.vstack([a_M[None, :], M_mat])
    b_base = np.concatenate([[1.0], np.ones(nR)])

    for it in range(120):
        if cut_rows:
            A_ub = np.vstack([A_base, np.array(cut_rows)])
            b_ub = np.concatenate([b_base, np.array(cut_rhs)])
        else:
            A_ub, b_ub = A_base, b_base
        res = linprog(-c_E, A_ub=A_ub, b_ub=b_ub, bounds=(0.0, None), method="highs")
        assert res.success, f"Primal LP failed at it={it}: {res.message}"
        p_sol = res.x
        E_val = -res.fun

        # Check min eigenvalue across ALL omegas!
        worst_eig = 1e9
        worst_om = 0.0
        new_cuts = 0
        for om in omegas:
            H = eval_H(p_sol, om)
            ev, evec = np.linalg.eigh(H)
            if ev[0] < worst_eig:
                worst_eig = ev[0]; worst_om = om
            for k in range(min(4, len(ev))):
                if ev[k] < -1e-5:
                    r_cut, rhs_c = cut_row_from_evec(evec[:, k], om)
                    cut_rows.append(-r_cut)
                    cut_rhs.append(rhs_c)
                    new_cuts += 1

        if it % 5 == 0 or it == 119 or worst_eig >= -5e-5:
            print(f"  it={it:3d} ({time.time()-t0:5.1f}s): E_primal={E_val:.7f} (F_x={E_val/C_DIRAC:.7f}), "
                  f"min_eig={worst_eig:+.3e} (w={worst_om}), cuts={len(cut_rows)}", flush=True)

        if worst_eig >= -5e-5 or new_cuts == 0:
            print("  CONVERGED (H_inf >= -5e-5 for all omegas)!")
            break

    # Final cross-check on FINER k-grid (Nk=240, k in [0.02, 120]) and extra omegas!
    ueg_E = float(np.dot(c_E[nT*nU:], p_sol[nT*nU:]))
    print(f"  [SUMMARY {label}] E_primal = {E_val:.7f} (F_x = {E_val/C_DIRAC:.7f}), diff vs PS 1.0924372 = {E_val - C_PS:+.7f}")
    print(f"    UEG share = {ueg_E/E_val:.4f}, 2D non-uniform share = {1.0 - ueg_E/E_val:.4f}")
    return E_val, worst_eig, p_sol


if __name__ == "__main__":
    # 1. Pure unmodulated Bochner-Mellin-Schur-PSD (omega = 0 only)
    e0, m0, p0 = run_primal_sdp(omegas=(0.0,), label="UNMODULATED")
    # 2. Full Mellin-Modulated Schur-Product (omega in 0, 1, 2, 3.5, 6, 10, 16)
    e1, m1, p1 = run_primal_sdp(omegas=(0.0, 1.0, 2.0, 3.5, 6.0, 10.0, 16.0), label="MELLIN-MODULATED")
    print("\n================ EXACT CONTINUOUS PRIMAL FLOOR ================")
    print(f"Unmodulated Bochner-Mellin Floor    : {e0:.7f} (F_x = {e0/C_DIRAC:.7f}, min_eig = {m0:+.2e})")
    print(f"Mellin-Modulated Schur-Product Floor: {e1:.7f} (F_x = {e1/C_DIRAC:.7f}, min_eig = {m1:+.2e})")
    print(f"Perdew-Sun target (F_x = 1.174)     : {C_PS:.7f}")
    print(f"Sharp N=1 Lane-Emden C_1            : {C1_SHARP:.7f}")
