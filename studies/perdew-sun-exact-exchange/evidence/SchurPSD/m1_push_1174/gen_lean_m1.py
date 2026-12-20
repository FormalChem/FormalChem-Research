#!/usr/bin/env python3
"""Generate a compact 3-width Gaussian-Mellin all-density certificate and fast pure-Nat M1CertData.lean."""

import math
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

SHIFT = 40
UNIT = 1 << SHIFT  # 2^40 = 1099511627776
UNIT_M1 = UNIT - 1
U2 = UNIT * UNIT
U3 = U2 * UNIT
U4 = U3 * UNIT
U5 = U4 * UNIT
U7 = UNIT ** 7
U15 = UNIT ** 15


def phi_f(x):
    return (1.0 - x / 3.0) * np.exp(-x / 2.0)


def pair_term_f(p, q, t, u):
    d = p * p + (q * t) ** 2
    r = 2.0 * p * q / d
    v = (p * p * q * q * t * t) / d
    x = v * u * u
    return 2.0 * (t ** 6) * u * (r ** 2.5) * phi_f(x)


def n_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def n_mul(a, b):
    return ((a[0] * b[0]) // UNIT, (a[1] * b[1] + UNIT_M1) // UNIT)


def n_scale(k, a):
    return (k * a[0], k * a[1])


def n_div(a, k):
    return (a[0] // k, (a[1] + k - 1) // k)


def n_recip_ge1(a):
    lo_d = max(UNIT, a[0])
    hi_d = max(UNIT, a[1])
    return (U2 // hi_d, (U2 + lo_d - 1) // lo_d)


def s_norm(s):
    lp, ln, hp, hn = s
    return (max(0, lp - ln), max(0, ln - lp), max(0, hp - hn), max(0, hn - hp))


def s_sub_nbox(p, n):
    return s_norm((p[0], n[1], p[1], n[0]))


def s_add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def s_sub(a, b):
    return (a[0] + b[3], a[1] + b[2], a[2] + b[1], a[3] + b[0])


def s_neg(s):
    return (s[3], s[2], s[1], s[0])


def s_mul_nbox_raw(a, s):
    return (
        (a[0] * s[0]) // UNIT,
        (a[1] * s[1] + UNIT_M1) // UNIT,
        (a[1] * s[2] + UNIT_M1) // UNIT,
        (a[0] * s[3]) // UNIT,
    )


def s_mul_nbox(a, s):
    return s_mul_nbox_raw(a, s_norm(s))


def s_scale_signed(g_abs, g_pos, s):
    t = s if g_pos else s_neg(s)
    return s_mul_nbox_raw((g_abs, g_abs), t)


def sqrt_nat_lo(r):
    if r == 0:
        return 0
    ru = r * UNIT
    if r >= 5 * UNIT:
        s0 = 2800000000000
    elif r >= 2 * UNIT:
        s0 = 1800000000000
    elif r >= UNIT:
        s0 = 1250000000000
    else:
        s0 = 800000000000
    s1 = (s0 + ru // s0) // 2 + 1
    s2 = (s1 + ru // s1) // 2 + 1
    s3 = (s2 + ru // s2) // 2 + 1
    q = ru // s3
    return s3 if s3 <= q else q


def sqrt_nat_hi(r):
    if r == 0:
        return 0
    ru = r * UNIT
    if r >= 5 * UNIT:
        s0 = 2800000000000
    elif r >= 2 * UNIT:
        s0 = 1800000000000
    elif r >= UNIT:
        s0 = 1250000000000
    else:
        s0 = 800000000000
    s1 = (s0 + ru // s0) // 2 + 1
    s2 = (s1 + ru // s1) // 2 + 1
    s3 = (s2 + ru // s2) // 2 + 1
    q = (ru + s3 - 1) // s3
    return q if s3 <= q else s3


def n_root(a):
    return (sqrt_nat_lo(a[0]), sqrt_nat_hi(a[1]))


def exp_neg_lo(m):
    if m == 0:
        return UNIT
    if m >= 20 * UNIT:
        return 0
    yh = (m + 127) // 128
    pos_lo = UNIT + (yh ** 2) // (2 * UNIT) + (yh ** 4) // (24 * U3)
    neg_hi = yh + (yh ** 3 + 6 * U2 - 1) // (6 * U2) + (yh ** 5 + 120 * U4 - 1) // (120 * U4)
    lo0 = max(0, pos_lo - neg_hi)
    a = (lo0 ** 16) // U15
    return (a ** 8) // U7


def exp_neg_hi(m):
    if m == 0:
        return UNIT
    if m >= 20 * UNIT:
        return 4096
    yl = m // 128
    pos_hi = (UNIT + (yl ** 2 + 2 * UNIT - 1) // (2 * UNIT)
              + (yl ** 4 + 24 * U3 - 1) // (24 * U3)
              + (yl ** 6 + 720 * U5 - 1) // (720 * U5))
    neg_lo = yl + (yl ** 3) // (6 * U2) + (yl ** 5) // (120 * U4)
    hi0 = min(UNIT, max(0, pos_hi - neg_lo))
    a = (hi0 ** 16 + U15 - 1) // U15
    return min(UNIT, (a ** 8 + U7 - 1) // U7)


def n_exp_neg(b):
    return (exp_neg_lo(b[1]), exp_neg_hi(b[0]))


def h_lo_at(knots_i, h_i, x_i):
    if x_i >= knots_i[-1]:
        return 0
    for k in range(len(knots_i) - 1):
        if knots_i[k] <= x_i <= knots_i[k + 1]:
            dx = knots_i[k + 1] - knots_i[k]
            num = h_i[k] * (knots_i[k + 1] - x_i) + h_i[k + 1] * (x_i - knots_i[k])
            return num // dx
    return 0


def lower_line_nat(knots_i, h_i, lo_i, hi_i):
    mid_i = (lo_i + hi_i) // 2
    mP, mN = 0, 0
    if mid_i < knots_i[-1]:
        for k in range(len(knots_i) - 1):
            if knots_i[k] <= mid_i <= knots_i[k + 1]:
                dx = knots_i[k + 1] - knots_i[k]
                if h_i[k + 1] >= h_i[k]:
                    mP = ((h_i[k + 1] - h_i[k]) * UNIT) // dx
                else:
                    mN = ((h_i[k] - h_i[k + 1]) * UNIT) // dx
                break
    pts = [lo_i, hi_i] + [xk for xk in knots_i if lo_i < xk < hi_i]
    best_p, best_n = None, None
    for x in pts:
        rp = h_lo_at(knots_i, h_i, x) + (mN * x) // UNIT
        rn = (mP * x + UNIT_M1) // UNIT
        cp, cn = max(0, rp - rn), max(0, rn - rp)
        if best_p is None:
            best_p, best_n = cp, cn
        elif cp + best_n < best_p + cn:
            best_p, best_n = cp, cn
    return (best_p, best_n, mP, mN)


def solve_certificate(widths=(3, 7, 13), margin=0.0065, tr_penalty=0.0007):
    knots_num = [0, 1, 2, 4, 6, 10, 14, 20, 28, 36, 48, 64, 80, 96]
    knots = np.array(knots_num, dtype=float) / 64.0
    widths_f = np.asarray(widths, dtype=float)
    M = len(widths)
    K = len(knots)

    tgrid = np.unique(np.r_[np.geomspace(1 / 32, 0.1, 16), np.linspace(0.1, 1.0, 55)])
    ugrid = np.unique(np.r_[knots, np.linspace(0, knots[-1], 140), np.geomspace(1e-4, 0.25, 55)])
    T, U = np.meshgrid(tgrid, ugrid, indexing="ij")
    t, u = T.ravel(), U.ravel()
    mask = u > 0
    t, u = t[mask], u[mask]

    dt = np.diff(knots)
    cost_h = np.zeros(K)
    cost_h[:-1] += (4 * np.pi / 6) * dt * (2 * knots[:-1] + knots[1:])
    cost_h[1:] += (4 * np.pi / 6) * dt * (knots[:-1] + 2 * knots[1:])

    def radial_mat(vals):
        idx = np.clip(np.searchsorted(knots, vals, side="right") - 1, 0, K - 2)
        frac = (vals - knots[idx]) / (knots[idx + 1] - knots[idx])
        act = vals <= knots[-1]
        i, r, f = idx[act], np.flatnonzero(act), frac[act]
        return sparse.coo_matrix((np.r_[1 - f, f], (np.tile(r, 2), np.r_[i, i + 1])), shape=(len(vals), K)).tocsc()

    col_alpha = sparse.csc_matrix((-t ** 3 * u * (1 + t))[:, None])
    mat_h = -(radial_mat(u) + radial_mat(t * u).multiply((t ** 6)[:, None]))
    fixed = sparse.hstack([col_alpha, mat_h], format="csc")
    m_vec = margin * (0.25 + 0.75 * t ** 2) * np.maximum(0.0, np.minimum(1.0, (knots[-1] - 0.05 - u) / 0.2))
    rhs = -(t ** 3) - m_vec * (t ** 3)

    ii, jj = np.triu_indices(M)
    packed = np.empty((len(t), len(ii)))
    for idx, (i, j) in enumerate(zip(ii, jj)):
        val = pair_term_f(widths_f[i], widths_f[j], t, u)
        if i != j:
            val = val + pair_term_f(widths_f[j], widths_f[i], t, u)
        packed[:, idx] = val
    mult = np.where(ii == jj, 1.0, 2.0)

    rng = np.random.default_rng(42)
    extra = rng.normal(size=(25, M))
    extra /= np.linalg.norm(extra, axis=1, keepdims=True)
    dirs = np.vstack([np.eye(M), extra])

    active = packed @ (dirs[:, ii] * dirs[:, jj]).T
    weight = 1.0 / np.maximum(t, 0.05) ** 3
    fixed_w = fixed.multiply(weight[:, None]).tocsc()
    rhs_w = rhs * weight

    for _ in range(25):
        n_dirs = active.shape[1]
        obj = np.r_[1.0, cost_h, np.full(n_dirs, tr_penalty)]
        bounds = [(0, None)] + [(0, None)] * (K - 1) + [(0, 0)] + [(0, None)] * n_dirs
        A = sparse.hstack([fixed_w, sparse.csc_matrix(active * weight[:, None])], format="csc")
        sol = linprog(obj, A_ub=A, b_ub=rhs_w, bounds=bounds, method="highs-ds")
        assert sol.success, sol.message
        dual = sol.ineqlin.marginals * weight
        mat = np.empty((M, M))
        mat[ii, jj] = (dual @ packed) / mult
        mat[jj, ii] = mat[ii, jj]
        eig, vec = np.linalg.eigh(mat)
        if eig[-1] <= tr_penalty + 1e-8:
            break
        add = vec[:, eig > tr_penalty + 1e-8].T
        dirs = np.vstack([dirs, add])
        active = np.column_stack([active, packed @ (add[:, ii] * add[:, jj]).T])

    w = sol.x[1 + K:]
    dirs_used = dirs[:len(w)]
    pos = w > 1e-12
    G = (dirs_used[pos].T * w[pos]) @ dirs_used[pos]
    eigs, evecs = np.linalg.eigh(G)
    idx = np.argsort(eigs)[::-1]
    eigs, evecs = eigs[idx], evecs[:, idx]
    C_mat = np.sqrt(np.maximum(0, eigs[:2]))[:, None] * evecs[:, :2].T
    C_num = np.round(C_mat * 128).astype(int)
    C_q = C_num / 128.0
    G_q = C_q.T @ C_q
    G_num14 = C_num.T @ C_num

    g_fixed = np.zeros(len(t))
    for i in range(M):
        for j in range(M):
            g_fixed += G_q[i, j] * pair_term_f(widths_f[i], widths_f[j], t, u)

    theta0 = 1.0 / 32.0
    K0 = 0.0
    for i in range(M):
        for j in range(M):
            r0 = 2.0 * widths_f[j] / widths_f[i]
            gij = G_q[i, j]
            if gij > 0:
                K0 += 2.0 * (theta0 ** 3) * gij * (r0 ** 2.5)
            elif gij < 0:
                K0 += 2.0 * (theta0 ** 3) * (-gij) * (r0 ** 2.5) * (1.0 / 18.0)

    B_est = 0.65 - K0
    h_floor = [max(0.0, (theta0 ** 3) * (1.0 - max(0.5, B_est) * xk)) * 1.2 if xk < knots[-1] else 0.0 for xk in knots]
    h_floor[0] = max(h_floor[0], 0.51)

    bounds2 = [(0, None)] + [(h_floor[k], None) for k in range(K - 1)] + [(0, 0)]
    sol2 = linprog(np.r_[1.0, cost_h], A_ub=fixed_w, b_ub=(rhs - g_fixed) * weight,
                   bounds=bounds2, method="highs-ds")
    assert sol2.success, sol2.message

    alpha_num = math.ceil((sol2.x[0] + 0.00015) * 4096)
    h_num = [math.ceil((sol2.x[1 + k] + (0.00008 if k < K - 1 else 0.0)) * 4096) for k in range(K)]
    h_num[-1] = 0
    alpha_q = Fraction(alpha_num, 4096)
    knots_q = [Fraction(kn, 64) for kn in knots_num]
    h_q = [Fraction(hn, 4096) for hn in h_num]

    slopes = [(h_q[k + 1] - h_q[k]) / (knots_q[k + 1] - knots_q[k]) for k in range(K - 1)] + [Fraction(0)]
    hinge_d = [slopes[k] - slopes[k - 1] for k in range(1, K)]
    for j in range(K):
        val = sum(hinge_d[k - 1] * max(Fraction(0), knots_q[k] - knots_q[j]) for k in range(1, K))
        assert val == h_q[j]

    radial_rat = sum(hinge_d[k - 1] * (knots_q[k] ** 3) / 6 for k in range(1, K))
    pi_hi = Fraction(31415926536, 10 ** 10)
    C_rat = alpha_q + 4 * pi_hi * radial_rat
    print(f"Certificate: C <= {float(C_rat):.8f} ({C_rat}), alpha={float(alpha_q):.6f} ({alpha_q})")
    print(f"  C_num = {C_num.tolist()}")
    print(f"  G_num = {G_num14.tolist()}")
    print(f"  h_num = {h_num}")
    print(f"  hinge_d = {[str(d) for d in hinge_d]}")
    print(f"  radial_rat = {radial_rat}")
    return widths, C_num, G_num14, alpha_num, knots_num, h_num, hinge_d, C_rat


def check_box_nat(widths, G_i, alpha_i, knots_i, h_i, tl, th, ul, uh):
    """Exact replica of Lean checkBox (single-eval Muu/Mtt, raw mul on corners, errHint)."""
    M = len(widths)
    aP, aN, mP, mN = lower_line_nat(knots_i, h_i, ul, uh)
    tu = n_mul((tl, th), (ul, uh))
    cP, cN, kP, kN = lower_line_nat(knots_i, h_i, tu[0], tu[1])

    tl2 = ((tl * tl) // UNIT, (tl * tl + UNIT_M1) // UNIT)
    th2 = ((th * th) // UNIT, (th * th + UNIT_M1) // UNIT)
    t2 = (tl2[0], th2[1])
    tl3 = n_mul(tl2, (tl, tl))
    th3 = n_mul(th2, (th, th))
    t4 = (n_mul(tl2, tl2)[0], n_mul(th2, th2)[1])
    t5 = (n_mul((t4[0], t4[0]), (tl, tl))[0], n_mul((t4[1], t4[1]), (th, th))[1])
    tl6 = n_mul(tl3, tl3)
    th6 = n_mul(th3, th3)
    t6 = (tl6[0], th6[1])
    ul2 = ((ul * ul) // UNIT, (ul * ul + UNIT_M1) // UNIT)
    uh2 = ((uh * uh) // UNIT, (uh * uh + UNIT_M1) // UNIT)

    def base_pt(t_i, t3, t6_pt, u_i):
        au1t = n_mul((alpha_i, alpha_i), n_mul((u_i, u_i), (UNIT + t_i, UNIT + t_i)))
        p1 = s_mul_nbox_raw(t3, s_sub_nbox((UNIT, UNIT), au1t))
        mu_s = s_sub_nbox(n_mul((mP, mP), (u_i, u_i)), n_mul((mN, mN), (u_i, u_i)))
        p2 = s_add((aP, aN, aP, aN), mu_s)
        tu_pt = n_mul((t_i, t_i), (u_i, u_i))
        ktu_s = s_sub_nbox(n_mul((kP, kP), tu_pt), n_mul((kN, kN), tu_pt))
        p3 = s_mul_nbox_raw(t6_pt, s_add((cP, cN, cP, cN), ktu_s))
        return s_sub(s_sub(p1, p2), p3)

    b00 = base_pt(tl, tl3, tl6, ul)
    b01 = base_pt(tl, tl3, tl6, uh)
    b10 = base_pt(th, th3, th6, ul)
    b11 = base_pt(th, th3, th6, uh)

    # Track ONLY needed components per field!
    # Corners: (hiP, hiN) ONLY!
    # guu, gtt: (loP, loN) ONLY!
    g00_p, g00_n = 0, 0
    g01_p, g01_n = 0, 0
    g10_p, g10_n = 0, 0
    g11_p, g11_n = 0, 0
    guu_p, guu_n = 0, 0
    gtt_p, gtt_n = 0, 0

    for i in range(M):
        p = widths[i]
        p2 = p * p
        for j in range(M):
            q = widths[j]
            q2 = q * q
            gij = G_i[i][j]
            g_abs = abs(gij)
            g_pos = gij >= 0

            dl = (p2 * UNIT + q2 * tl2[0], p2 * UNIT + q2 * tl2[1])
            dh = (p2 * UNIT + q2 * th2[0], p2 * UNIT + q2 * th2[1])
            inv_dl = n_recip_ge1(dl)
            inv_dh = n_recip_ge1(dh)
            rl = n_scale(2 * p * q, inv_dl)
            rh = n_scale(2 * p * q, inv_dh)
            r52_l = n_mul(n_mul(rl, rl), n_root(rl))
            r52_h = n_mul(n_mul(rh, rh), n_root(rh))
            r52_box = (r52_h[0], r52_l[1])

            vl = n_mul(n_scale(p2 * q2, tl2), inv_dl)
            vh = n_mul(n_scale(p2 * q2, th2), inv_dh)
            v_box = (vl[0], vh[1])

            x00 = n_mul(vl, ul2)
            x01 = n_mul(vl, uh2)
            x10 = n_mul(vh, ul2)
            x11 = n_mul(vh, uh2)
            e00 = n_exp_neg(n_div(x00, 2))
            e01 = n_exp_neg(n_div(x01, 2))
            e10 = n_exp_neg(n_div(x10, 2))
            e11 = n_exp_neg(n_div(x11, 2))

            def add_corner(cp, cn, r52, e_b, x_b):
                # upper bound on gij * r52 * e * (1 - x/3)
                # Notice 1 - x/3 has s_sub_nbox: (lp, ln, hp, hn)
                # Multiply by (g_abs * r52 * e) (nonneg!)
                sc = n_mul((g_abs, g_abs), n_mul(r52, e_b))
                diff = s_sub_nbox((UNIT, UNIT), n_div(x_b, 3))
                if g_pos:
                    return cp + (sc[1] * diff[2] + UNIT_M1) // UNIT, cn + (sc[0] * diff[3]) // UNIT
                else:
                    return cp + (sc[1] * diff[1] + UNIT_M1) // UNIT, cn + (sc[0] * diff[0]) // UNIT

            g00_p, g00_n = add_corner(g00_p, g00_n, r52_l, e00, x00)
            g01_p, g01_n = add_corner(g01_p, g01_n, r52_l, e01, x01)
            g10_p, g10_n = add_corner(g10_p, g10_n, r52_h, e10, x10)
            g11_p, g11_n = add_corner(g11_p, g11_n, r52_h, e11, x11)

            x_box = (x00[0], x11[1])
            ex = (e11[0], e00[1])
            x2 = n_mul(x_box, x_box)
            x3 = n_mul(x2, x_box)

            # guu lower bound: gij * pref_u * pu2_s
            pu2_s = s_sub_nbox(n_div(n_scale(10, x_box), 3), n_add((5 * UNIT, 5 * UNIT), n_div(x2, 3)))
            sc_u = n_mul((g_abs, g_abs), n_mul(n_mul(r52_box, v_box), ex))
            if g_pos:
                guu_p += (sc_u[0] * pu2_s[0]) // UNIT
                guu_n += (sc_u[1] * pu2_s[1] + UNIT_M1) // UNIT
            else:
                guu_p += (sc_u[0] * pu2_s[3]) // UNIT
                guu_n += (sc_u[1] * pu2_s[2] + UNIT_M1) // UNIT

            # gtt lower bound: gij * pref_t * h2_s
            c = (p2 * inv_dh[0], p2 * inv_dl[1])
            cx = n_mul(c, x_box)
            cx2 = n_mul(c, x2)
            cx3 = n_mul(c, x3)
            h2_pos = n_add(n_add(n_scale(105, c), n_scale(10, x_box)), n_scale(21, cx2))
            h2_neg = n_add(n_add((15 * UNIT, 15 * UNIT), n_scale(105, cx)), n_add(x2, cx3))
            h2_s = s_sub_nbox(h2_pos, h2_neg)
            sc_t = n_mul((g_abs, g_abs), n_mul(n_mul(r52_box, n_div(c, 3)), ex))
            if g_pos:
                gtt_p += (sc_t[0] * h2_s[0]) // UNIT
                gtt_n += (sc_t[1] * h2_s[1] + UNIT_M1) // UNIT
            else:
                gtt_p += (sc_t[0] * h2_s[3]) // UNIT
                gtt_n += (sc_t[1] * h2_s[2] + UNIT_M1) // UNIT

    # Corners: b + (2 * t6 * u) * (g_p - g_n) using raw mul (no norm on g needed since t6*u is a point!)
    def corner_hi(b, t6_pt, u_i, gp, gn):
        sc = n_scale(2, n_mul(t6_pt, (u_i, u_i)))
        hp = b[2] + (sc[1] * gp + UNIT_M1) // UNIT
        hn = b[3] + (sc[0] * gn) // UNIT
        return hp, hn

    c00p, c00n = corner_hi(b00, tl6, ul, g00_p, g00_n)
    c01p, c01n = corner_hi(b01, tl6, uh, g01_p, g01_n)
    c10p, c10n = corner_hi(b10, th6, ul, g10_p, g10_n)
    c11p, c11n = corner_hi(b11, th6, uh, g11_p, g11_n)
    cmax = max(c00p - c00n, c01p - c01n, c10p - c10n, c11p - c11n)

    t = (tl, th)
    u = (ul, uh)
    d2t_pos = n_add(n_scale(6, t),
                    n_add(n_mul(n_scale(30, t4), (cN, cN)),
                          n_mul(n_scale(42, t5), n_mul((kN, kN), u))))
    d2t_neg = n_add(n_mul((alpha_i, alpha_i), n_mul(u, n_add(n_scale(6, t), n_scale(12, t2)))),
                    n_add(n_mul(n_scale(30, t4), (cP, cP)),
                          n_mul(n_scale(42, t5), n_mul((kP, kP), u))))
    # Single-use lower bound of d2Sdu2 = (2*t6*u) * guu => Muu = max(0, -d2Sdu2_lo)
    # Wait: guu_lo >= guu_p - guu_n, so -guu_lo <= guu_n - guu_p (Nat sub!)
    sc_du2_hi = n_scale(2, n_mul(t6, u))[1]
    Muu = (sc_du2_hi * max(0, guu_n - guu_p) + UNIT_M1) // UNIT

    # Single-use lower bound of d2Sdt2 = (d2t_pos - d2t_neg) + (2*t4*u) * gtt
    # Notice: -d2Sdt2_lo <= (d2t_neg.hi + sc_dt2_hi * (gtt_n - gtt_p) / unit) - d2t_pos.lo!
    sc_dt2_hi = n_scale(2, n_mul(t4, u))[1]
    gtt_neg_scaled = (sc_dt2_hi * max(0, gtt_n - gtt_p) + UNIT_M1) // UNIT
    Mtt = max(0, d2t_neg[1] + gtt_neg_scaled - d2t_pos[0])

    du = uh - ul
    dt = th - tl
    du2 = (du * du + UNIT_M1) // UNIT
    dt2 = (dt * dt + UNIT_M1) // UNIT
    err_u = (Muu * du2 + 8 * UNIT - 1) // (8 * UNIT)
    err_t = (Mtt * dt2 + 8 * UNIT - 1) // (8 * UNIT)
    err = err_t + err_u
    return cmax + err, err_t, err_u, cmax, err


def build_tree(widths, G_i, alpha_i, knots_i, h_i, tl, th, ul, uh, depth=0):
    ub, et, eu, cmax, err = check_box_nat(widths, G_i, alpha_i, knots_i, h_i, tl, th, ul, uh)
    if ub <= 0:
        return ("leaf", err), 1, depth
    assert depth < 14, f"Exceeded depth at t=[{tl/UNIT},{th/UNIT}] u=[{ul/UNIT},{uh/UNIT}] ub={ub/UNIT}"
    if cmax > 0:
        split_t = (th - tl) * 2 > (uh - ul) * 10
    else:
        split_t = et > eu
    if split_t:
        mid = (tl + th) // 2
        assert mid * 2 == tl + th
        lt, ln, ld = build_tree(widths, G_i, alpha_i, knots_i, h_i, tl, mid, ul, uh, depth + 1)
        rt, rn, rd = build_tree(widths, G_i, alpha_i, knots_i, h_i, mid, th, ul, uh, depth + 1)
        return ("t", lt, rt), ln + rn, max(ld, rd)
    else:
        mid = (ul + uh) // 2
        assert mid * 2 == ul + uh
        lt, ln, ld = build_tree(widths, G_i, alpha_i, knots_i, h_i, tl, th, ul, mid, depth + 1)
        rt, rn, rd = build_tree(widths, G_i, alpha_i, knots_i, h_i, tl, th, mid, uh, depth + 1)
        return ("u", lt, rt), ln + rn, max(ld, rd)


def fmt_tree(tr):
    kind = tr[0]
    if kind == "leaf":
        return f"(.leaf {tr[1]})"
    elif kind == "t":
        return f"(.splitT {fmt_tree(tr[1])} {fmt_tree(tr[2])})"
    else:
        return f"(.splitU {fmt_tree(tr[1])} {fmt_tree(tr[2])})"


def emit_lean(widths, C_num, G_num14, alpha_num, knots_num, h_num, slabs, slab_trees, total_leaves, C_rat, out_path):
    lines = []
    lines.append("set_option autoImplicit false")
    lines.append("set_option relaxedAutoImplicit false")
    lines.append("set_option maxRecDepth 100000")
    lines.append("set_option maxHeartbeats 100000000")
    lines.append("")
    lines.append("namespace PerdewSunSchurPSD.M1Interval")
    lines.append("")
    lines.append("/-- Fixed-point scale 2^40 = 1099511627776 (pure Nat for GMP kernel speed). -/")
    lines.append(f"def unit : Nat := {UNIT}")
    lines.append(f"def unitM1 : Nat := {UNIT_M1}")
    lines.append(f"def u2 : Nat := {U2}")
    lines.append(f"def u3 : Nat := {U3}")
    lines.append(f"def u4 : Nat := {U4}")
    lines.append(f"def u5 : Nat := {U5}")
    lines.append(f"def u7 : Nat := {U7}")
    lines.append(f"def u15 : Nat := {U15}")
    lines.append("")
    lines.append("/-- Nonnegative interval `[lo / unit, hi / unit]`. -/")
    lines.append("structure NBox where")
    lines.append("  lo : Nat")
    lines.append("  hi : Nat")
    lines.append("deriving Repr, DecidableEq")
    lines.append("")
    lines.append("/-- Signed interval `[(loP - loN) / unit, (hiP - hiN) / unit]`. -/")
    lines.append("structure SBox where")
    lines.append("  loP : Nat")
    lines.append("  loN : Nat")
    lines.append("  hiP : Nat")
    lines.append("  hiN : Nat")
    lines.append("deriving Repr, DecidableEq")
    lines.append("")
    lines.append("def NBox.add (a b : NBox) : NBox := ⟨a.lo + b.lo, a.hi + b.hi⟩")
    lines.append("def NBox.mul (a b : NBox) : NBox := ⟨(a.lo * b.lo) / unit, (a.hi * b.hi + unitM1) / unit⟩")
    lines.append("def NBox.scale (k : Nat) (a : NBox) : NBox := ⟨k * a.lo, k * a.hi⟩")
    lines.append("def NBox.divNat (a : NBox) (k : Nat) : NBox := ⟨a.lo / k, (a.hi + k - 1) / k⟩")
    lines.append("def NBox.recipGe1 (a : NBox) : NBox :=")
    lines.append("  let loD := if Nat.ble unit a.lo then a.lo else unit")
    lines.append("  let hiD := if Nat.ble unit a.hi then a.hi else unit")
    lines.append("  ⟨u2 / hiD, (u2 + loD - 1) / loD⟩")
    lines.append("")
    lines.append("def SBox.norm (s : SBox) : SBox :=")
    lines.append("  ⟨s.loP - s.loN, s.loN - s.loP, s.hiP - s.hiN, s.hiN - s.hiP⟩")
    lines.append("def SBox.subNBox (p n : NBox) : SBox := SBox.norm ⟨p.lo, n.hi, p.hi, n.lo⟩")
    lines.append("def SBox.add (a b : SBox) : SBox := ⟨a.loP + b.loP, a.loN + b.loN, a.hiP + b.hiP, a.hiN + b.hiN⟩")
    lines.append("def SBox.sub (a b : SBox) : SBox := ⟨a.loP + b.hiN, a.loN + b.hiP, a.hiP + b.loN, a.hiN + b.loP⟩")
    lines.append("def SBox.mulNBoxRaw (a : NBox) (s : SBox) : SBox :=")
    lines.append("  ⟨(a.lo * s.loP) / unit, (a.hi * s.loN + unitM1) / unit,")
    lines.append("   (a.hi * s.hiP + unitM1) / unit, (a.lo * s.hiN) / unit⟩")
    lines.append("")
    lines.append("/-- Untrusted 3-step Newton hint for sqrt(r * unit), strictly positive. -/")
    lines.append("def sqrtHint (r : Nat) : Nat :=")
    lines.append("  let ru := r * unit")
    lines.append("  let s0 := if Nat.ble 5497558138880 r then 2800000000000")
    lines.append("    else if Nat.ble 2199023255552 r then 1800000000000")
    lines.append("    else if Nat.ble unit r then 1250000000000")
    lines.append("    else 800000000000")
    lines.append("  let s1 := (s0 + ru / s0) / 2 + 1")
    lines.append("  let s2 := (s1 + ru / s1) / 2 + 1")
    lines.append("  (s2 + ru / s2) / 2 + 1")
    lines.append("")
    lines.append("/-- Sound AM-GM square-root bounds for `r : Nat` in `unit` scale. -/")
    lines.append("def sqrtNatLo (r : Nat) : Nat :=")
    lines.append("  if Nat.beq r 0 then 0 else")
    lines.append("    let s := sqrtHint r")
    lines.append("    let q := (r * unit) / s")
    lines.append("    if Nat.ble s q then s else q")
    lines.append("")
    lines.append("def sqrtNatHi (r : Nat) : Nat :=")
    lines.append("  if Nat.beq r 0 then 0 else")
    lines.append("    let s := sqrtHint r")
    lines.append("    let q := (r * unit + s - 1) / s")
    lines.append("    if Nat.ble s q then q else s")
    lines.append("")
    lines.append("def NBox.root (a : NBox) : NBox := ⟨sqrtNatLo a.lo, sqrtNatHi a.hi⟩")
    lines.append("")
    lines.append("/-- Sound point bounds of `exp(-m / unit)` via range reduction by 128 and degree-5/6 Taylor. -/")
    lines.append("def expNegNatLo (m : Nat) : Nat :=")
    lines.append("  if Nat.beq m 0 then unit")
    lines.append("  else if Nat.ble 21990232555520 m then 0")
    lines.append("  else")
    lines.append("    let yh := (m + 127) / 128")
    lines.append("    let posLo := unit + (Nat.pow yh 2) / (2 * unit) + (Nat.pow yh 4) / (24 * u3)")
    lines.append("    let negHi := yh + (Nat.pow yh 3 + 6 * u2 - 1) / (6 * u2) + (Nat.pow yh 5 + 120 * u4 - 1) / (120 * u4)")
    lines.append("    let a := (Nat.pow (posLo - negHi) 16) / u15")
    lines.append("    (Nat.pow a 8) / u7")
    lines.append("")
    lines.append("def expNegNatHi (m : Nat) : Nat :=")
    lines.append("  if Nat.beq m 0 then unit")
    lines.append("  else if Nat.ble 21990232555520 m then 4096")
    lines.append("  else")
    lines.append("    let yl := m / 128")
    lines.append("    let posHi := unit + (Nat.pow yl 2 + 2 * unit - 1) / (2 * unit)")
    lines.append("      + (Nat.pow yl 4 + 24 * u3 - 1) / (24 * u3)")
    lines.append("      + (Nat.pow yl 6 + 720 * u5 - 1) / (720 * u5)")
    lines.append("    let negLo := yl + (Nat.pow yl 3) / (6 * u2) + (Nat.pow yl 5) / (120 * u4)")
    lines.append("    let hi0 := if Nat.ble unit (posHi - negLo) then unit else posHi - negLo")
    lines.append("    let a := (Nat.pow hi0 16 + u15 - 1) / u15")
    lines.append("    let res := (Nat.pow a 8 + u7 - 1) / u7")
    lines.append("    if Nat.ble unit res then unit else res")
    lines.append("")
    lines.append("def NBox.expNeg (b : NBox) : NBox := ⟨expNegNatLo b.hi, expNegNatHi b.lo⟩")
    lines.append("")
    lines.append("-- Certificate parameters (exact dyadic rationals in unit = 2^40 scale)")
    lines.append(f"def certAlphaNum : Nat := {alpha_num}")
    lines.append(f"def certAlpha : Nat := {alpha_num * (UNIT // 4096)}")
    lines.append(f"def certWidths : List Nat := {list(widths)}")
    lines.append("structure Term where")
    lines.append("  p : Nat")
    lines.append("  q : Nat")
    lines.append("  gAbs : Nat")
    lines.append("  gPos : Bool")
    lines.append("deriving Repr, DecidableEq")
    lines.append("")
    G_i = [[int(G_num14[i, j]) * (UNIT // 16384) for j in range(3)] for i in range(3)]
    term_strs = [
        f"⟨{widths[i]}, {widths[j]}, {abs(G_i[i][j])}, {'true' if G_i[i][j] >= 0 else 'false'}⟩"
        for i in range(3) for j in range(3)
    ]
    lines.append("def certTerms : List Term := [\n  " + ",\n  ".join(term_strs) + "\n]")
    lines.append("")
    knots_i = [kn * (UNIT // 64) for kn in knots_num]
    h_i = [hn * (UNIT // 4096) for hn in h_num]
    lines.append(f"def certKnots : List Nat := {knots_i}")
    lines.append(f"def certHeights : List Nat := {h_i}")
    seg_strs = [f"  ({knots_i[k]}, {knots_i[k+1]}, {h_i[k]}, {h_i[k+1]})" for k in range(len(knots_i) - 1)]
    lines.append("def certSegments : List (Nat × Nat × Nat × Nat) := [\n" + ",\n".join(seg_strs) + "\n]")
    lines.append("")
    lines.append("def hLoAtSegs : List (Nat × Nat × Nat × Nat) → Nat → Nat")
    lines.append("  | [], _ => 0")
    lines.append("  | (x0, x1, y0, y1) :: rest, x =>")
    lines.append("    if Nat.ble x0 x && Nat.ble x x1 then (y0 * (x1 - x) + y1 * (x - x0)) / (x1 - x0)")
    lines.append("    else hLoAtSegs rest x")
    lines.append("")
    lines.append("def hLoAt (x : Nat) : Nat := hLoAtSegs certSegments x")
    lines.append("")
    lines.append("def slopeAtSegs : List (Nat × Nat × Nat × Nat) → Nat → Nat × Nat")
    lines.append("  | [], _ => (0, 0)")
    lines.append("  | (x0, x1, y0, y1) :: rest, x =>")
    lines.append("    if Nat.ble x0 x && Nat.ble x x1 then")
    lines.append("      if Nat.ble y0 y1 then (((y1 - y0) * unit) / (x1 - x0), 0)")
    lines.append("      else (0, ((y0 - y1) * unit) / (x1 - x0))")
    lines.append("    else slopeAtSegs rest x")
    lines.append("")
    lines.append("def interceptAt (mP mN x : Nat) : Nat × Nat :=")
    lines.append("  let rp := hLoAt x + (mN * x) / unit")
    lines.append("  let rn := (mP * x + unitM1) / unit")
    lines.append("  (rp - rn, rn - rp)")
    lines.append("")
    lines.append("def minPair (a b : Nat × Nat) : Nat × Nat :=")
    lines.append("  if Nat.ble (a.1 + b.2) (b.1 + a.2) then a else b")
    lines.append("")
    lines.append("def minIntercept (mP mN : Nat) (l : List Nat) (acc : Nat × Nat) : Nat × Nat :=")
    lines.append("  l.foldl (fun a x => minPair a (interceptAt mP mN x)) acc")
    lines.append("")
    lines.append("def lowerLine (lo hi : Nat) : Nat × Nat × Nat × Nat :=")
    lines.append("  let mid := (lo + hi) / 2")
    lines.append("  let mp := slopeAtSegs certSegments mid")
    lines.append("  let a0 := minPair (interceptAt mp.1 mp.2 lo) (interceptAt mp.1 mp.2 hi)")
    lines.append("  let inner := certKnots.filter (fun xk => Nat.ble (lo + 1) xk && Nat.ble (xk + 1) hi)")
    lines.append("  let res := minIntercept mp.1 mp.2 inner a0")
    lines.append("  (res.1, res.2, mp.1, mp.2)")
    lines.append("")
    lines.append("def basePtHi (aP aN mP mN cP cN kP kN t_i : Nat) (t3 t6 : NBox) (u_i : Nat) : Nat × Nat :=")
    lines.append("  let au1t := NBox.mul ⟨certAlpha, certAlpha⟩ (NBox.mul ⟨u_i, u_i⟩ ⟨unit + t_i, unit + t_i⟩)")
    lines.append("  let p1 := SBox.mulNBoxRaw t3 (SBox.subNBox ⟨unit, unit⟩ au1t)")
    lines.append("  let muS := SBox.subNBox (NBox.mul ⟨mP, mP⟩ ⟨u_i, u_i⟩) (NBox.mul ⟨mN, mN⟩ ⟨u_i, u_i⟩)")
    lines.append("  let p2 := SBox.add ⟨aP, aN, aP, aN⟩ muS")
    lines.append("  let tuPt := NBox.mul ⟨t_i, t_i⟩ ⟨u_i, u_i⟩")
    lines.append("  let ktuS := SBox.subNBox (NBox.mul ⟨kP, kP⟩ tuPt) (NBox.mul ⟨kN, kN⟩ tuPt)")
    lines.append("  let p3 := SBox.mulNBoxRaw t6 (SBox.add ⟨cP, cN, cP, cN⟩ ktuS)")
    lines.append("  let res := SBox.sub (SBox.sub p1 p2) p3")
    lines.append("  (res.hiP, res.hiN)")
    lines.append("")
    lines.append("def cornerContrib (gAbs : Nat) (gPos : Bool) (r52 e x : NBox) : Nat × Nat :=")
    lines.append("  let sc := NBox.mul ⟨gAbs, gAbs⟩ (r52.mul e)")
    lines.append("  let d := SBox.subNBox ⟨unit, unit⟩ (x.divNat 3)")
    lines.append("  if gPos then ((sc.hi * d.hiP + unitM1) / unit, (sc.lo * d.hiN) / unit)")
    lines.append("  else ((sc.hi * d.loN + unitM1) / unit, (sc.lo * d.loP) / unit)")
    lines.append("")
    lines.append("def loContrib (gAbs : Nat) (gPos : Bool) (pref : NBox) (d : SBox) : Nat × Nat :=")
    lines.append("  let sc := NBox.mul ⟨gAbs, gAbs⟩ pref")
    lines.append("  if gPos then ((sc.lo * d.loP) / unit, (sc.hi * d.loN + unitM1) / unit)")
    lines.append("  else ((sc.lo * d.hiN) / unit, (sc.hi * d.hiP + unitM1) / unit)")
    lines.append("")
    lines.append("structure Acc where")
    for fn in ["g00P", "g00N", "g01P", "g01N", "g10P", "g10N", "g11P", "g11N", "guuP", "guuN", "gttP", "gttN"]:
        lines.append(f"  {fn} : Nat")
    lines.append("")
    lines.append("def zeroAcc : Acc := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩")
    lines.append("")
    lines.append("def accumTerm (tl2 th2 ul2 uh2 : NBox) (acc : Acc) (tm : Term) : Acc :=")
    lines.append("  let p := tm.p; let q := tm.q")
    lines.append("  let p2 := p * p; let q2 := q * q")
    lines.append("  let dl : NBox := ⟨p2 * unit + q2 * tl2.lo, p2 * unit + q2 * tl2.hi⟩")
    lines.append("  let dh : NBox := ⟨p2 * unit + q2 * th2.lo, p2 * unit + q2 * th2.hi⟩")
    lines.append("  let inv_dl := dl.recipGe1")
    lines.append("  let inv_dh := dh.recipGe1")
    lines.append("  let rl := inv_dl.scale (2 * p * q)")
    lines.append("  let rh := inv_dh.scale (2 * p * q)")
    lines.append("  let r52_l := (rl.mul rl).mul rl.root")
    lines.append("  let r52_h := (rh.mul rh).mul rh.root")
    lines.append("  let r52_box : NBox := ⟨r52_h.lo, r52_l.hi⟩")
    lines.append("  let vl := (tl2.scale (p2 * q2)).mul inv_dl")
    lines.append("  let vh := (th2.scale (p2 * q2)).mul inv_dh")
    lines.append("  let v_box : NBox := ⟨vl.lo, vh.hi⟩")
    lines.append("  let x00 := vl.mul ul2")
    lines.append("  let x01 := vl.mul uh2")
    lines.append("  let x10 := vh.mul ul2")
    lines.append("  let x11 := vh.mul uh2")
    lines.append("  let e00 := (x00.divNat 2).expNeg")
    lines.append("  let e01 := (x01.divNat 2).expNeg")
    lines.append("  let e10 := (x10.divNat 2).expNeg")
    lines.append("  let e11 := (x11.divNat 2).expNeg")
    lines.append("  let k00 := cornerContrib tm.gAbs tm.gPos r52_l e00 x00")
    lines.append("  let k01 := cornerContrib tm.gAbs tm.gPos r52_l e01 x01")
    lines.append("  let k10 := cornerContrib tm.gAbs tm.gPos r52_h e10 x10")
    lines.append("  let k11 := cornerContrib tm.gAbs tm.gPos r52_h e11 x11")
    lines.append("  let x_box : NBox := ⟨x00.lo, x11.hi⟩")
    lines.append("  let ex : NBox := ⟨e11.lo, e00.hi⟩")
    lines.append("  let x2 := x_box.mul x_box")
    lines.append("  let x3 := x2.mul x_box")
    lines.append("  let pu2_s := SBox.subNBox ((x_box.scale 10).divNat 3) (NBox.add ⟨5 * unit, 5 * unit⟩ (x2.divNat 3))")
    lines.append("  let pref_u := (r52_box.mul v_box).mul ex")
    lines.append("  let ku := loContrib tm.gAbs tm.gPos pref_u pu2_s")
    lines.append("  let c : NBox := ⟨p2 * inv_dh.lo, p2 * inv_dl.hi⟩")
    lines.append("  let cx := c.mul x_box")
    lines.append("  let cx2 := c.mul x2")
    lines.append("  let cx3 := c.mul x3")
    lines.append("  let h2_pos := ((c.scale 105).add (x_box.scale 10)).add (cx2.scale 21)")
    lines.append("  let h2_neg := ((NBox.mk (15 * unit) (15 * unit)).add (cx.scale 105)).add (x2.add cx3)")
    lines.append("  let h2_s := SBox.subNBox h2_pos h2_neg")
    lines.append("  let pref_t := (r52_box.mul (c.divNat 3)).mul ex")
    lines.append("  let kt := loContrib tm.gAbs tm.gPos pref_t h2_s")
    lines.append("  ⟨acc.g00P + k00.1, acc.g00N + k00.2,")
    lines.append("   acc.g01P + k01.1, acc.g01N + k01.2,")
    lines.append("   acc.g10P + k10.1, acc.g10N + k10.2,")
    lines.append("   acc.g11P + k11.1, acc.g11N + k11.2,")
    lines.append("   acc.guuP + ku.1, acc.guuN + ku.2,")
    lines.append("   acc.gttP + kt.1, acc.gttN + kt.2⟩")
    lines.append("")
    lines.append("def checkCorner (b : Nat × Nat) (t6 : NBox) (u_i gP gN errHint : Nat) : Bool :=")
    lines.append("  let sc := (t6.mul ⟨u_i, u_i⟩).scale 2")
    lines.append("  Nat.ble (b.1 + (sc.hi * gP + unitM1) / unit + errHint) (b.2 + (sc.lo * gN) / unit)")
    lines.append("")
    lines.append("def checkBox (tl th ul uh errHint : Nat) : Bool :=")
    lines.append("  if !(Nat.ble 1 tl && Nat.ble tl th && Nat.ble ul uh) then false else")
    lines.append("  let llU := lowerLine ul uh")
    lines.append("  let aP := llU.1; let aN := llU.2.1; let mP := llU.2.2.1; let mN := llU.2.2.2")
    lines.append("  let tu := NBox.mul ⟨tl, th⟩ ⟨ul, uh⟩")
    lines.append("  let llTU := lowerLine tu.lo tu.hi")
    lines.append("  let cP := llTU.1; let cN := llTU.2.1; let kP := llTU.2.2.1; let kN := llTU.2.2.2")
    lines.append("  let tl2 : NBox := ⟨(tl * tl) / unit, (tl * tl + unitM1) / unit⟩")
    lines.append("  let th2 : NBox := ⟨(th * th) / unit, (th * th + unitM1) / unit⟩")
    lines.append("  let t2 : NBox := ⟨tl2.lo, th2.hi⟩")
    lines.append("  let tl3 := tl2.mul ⟨tl, tl⟩")
    lines.append("  let th3 := th2.mul ⟨th, th⟩")
    lines.append("  let t4 : NBox := ⟨(tl2.mul tl2).lo, (th2.mul th2).hi⟩")
    lines.append("  let t5 : NBox := ⟨(NBox.mul ⟨t4.lo, t4.lo⟩ ⟨tl, tl⟩).lo, (NBox.mul ⟨t4.hi, t4.hi⟩ ⟨th, th⟩).hi⟩")
    lines.append("  let tl6 := tl3.mul tl3")
    lines.append("  let th6 := th3.mul th3")
    lines.append("  let t6 : NBox := ⟨tl6.lo, th6.hi⟩")
    lines.append("  let ul2 : NBox := ⟨(ul * ul) / unit, (ul * ul + unitM1) / unit⟩")
    lines.append("  let uh2 : NBox := ⟨(uh * uh) / unit, (uh * uh + unitM1) / unit⟩")
    lines.append("  let acc := certTerms.foldl (accumTerm tl2 th2 ul2 uh2) zeroAcc")
    lines.append("  let t : NBox := ⟨tl, th⟩")
    lines.append("  let u : NBox := ⟨ul, uh⟩")
    lines.append("  let d2tPos := (t.scale 6).add (((t4.scale 30).mul ⟨cN, cN⟩).add ((t5.scale 42).mul (NBox.mul ⟨kN, kN⟩ u)))")
    lines.append("  let d2tNeg := (NBox.mul ⟨certAlpha, certAlpha⟩ (u.mul ((t.scale 6).add (t2.scale 12)))).add")
    lines.append("    (((t4.scale 30).mul ⟨cP, cP⟩).add ((t5.scale 42).mul (NBox.mul ⟨kP, kP⟩ u)))")
    lines.append("  let scDu2Hi := ((t6.mul u).scale 2).hi")
    lines.append("  let Muu := (scDu2Hi * (acc.guuN - acc.guuP) + unitM1) / unit")
    lines.append("  let scDt2Hi := ((t4.mul u).scale 2).hi")
    lines.append("  let Mtt := (d2tNeg.hi + (scDt2Hi * (acc.gttN - acc.gttP) + unitM1) / unit) - d2tPos.lo")
    lines.append("  let du := uh - ul")
    lines.append("  let dt := th - tl")
    lines.append("  let du2 := (du * du + unitM1) / unit")
    lines.append("  let dt2 := (dt * dt + unitM1) / unit")
    lines.append("  let err := (Muu * du2 + 8 * unit - 1) / (8 * unit) + (Mtt * dt2 + 8 * unit - 1) / (8 * unit)")
    lines.append("  Nat.ble err errHint &&")
    lines.append("  checkCorner (basePtHi aP aN mP mN cP cN kP kN tl tl3 tl6 ul) tl6 ul acc.g00P acc.g00N errHint &&")
    lines.append("  checkCorner (basePtHi aP aN mP mN cP cN kP kN tl tl3 tl6 uh) tl6 uh acc.g01P acc.g01N errHint &&")
    lines.append("  checkCorner (basePtHi aP aN mP mN cP cN kP kN th th3 th6 ul) th6 ul acc.g10P acc.g10N errHint &&")
    lines.append("  checkCorner (basePtHi aP aN mP mN cP cN kP kN th th3 th6 uh) th6 uh acc.g11P acc.g11N errHint")
    lines.append("")
    lines.append("/-- Analytic small-theta tail check on (0, 1/32]. -/")
    lines.append("def smallThetaK0Hi : Nat :=")
    lines.append("  let t0_3 : Nat := unit / 32768")
    lines.append("  let raw := certTerms.foldl (fun acc tm =>")
    lines.append("    let r0_hi := (2 * tm.q * unit + tm.p - 1) / tm.p")
    lines.append("    let r0 : NBox := ⟨0, r0_hi⟩")
    lines.append("    let r52_hi := ((r0.mul r0).mul r0.root).hi")
    lines.append("    let contrib := if tm.gPos then (tm.gAbs * r52_hi + unitM1) / unit")
    lines.append("      else (tm.gAbs * r52_hi + 18 * unit - 1) / (18 * unit)")
    lines.append("    acc + contrib) 0")
    lines.append("  (2 * t0_3 * raw + unitM1) / unit")
    lines.append("")
    lines.append("def smallThetaTailOK : Bool :=")
    lines.append("  let t0_3 : Nat := unit / 32768")
    lines.append("  let bLo := certAlpha - smallThetaK0Hi")
    lines.append("  let okB := Nat.ble (smallThetaK0Hi + 1) certAlpha && Nat.ble unit ((bLo * 1649267441664) / unit)")
    lines.append("  let okKnots := (certKnots.zip certHeights).all fun (xk, hk) =>")
    lines.append("    let rhs := (t0_3 * (unit - (bLo * xk) / unit) + unitM1) / unit")
    lines.append("    Nat.ble rhs hk")
    lines.append("  okB && okKnots")
    lines.append("")
    lines.append("/-- Analytic large-u tail check for u >= 2 on a theta slab [tl, th]. -/")
    lines.append("def largeUTailSlabOK (tl th : Nat) : Bool :=")
    lines.append("  if !(Nat.ble 1 tl && Nat.ble tl th) then false else")
    lines.append("  let tl2 : NBox := ⟨(tl * tl) / unit, (tl * tl + unitM1) / unit⟩")
    lines.append("  let th3_hi := (((th * th + unitM1) / unit) * th + unitM1) / unit")
    lines.append("  let raw := certTerms.foldl (fun acc tm =>")
    lines.append("    let p2 := tm.p * tm.p; let q2 := tm.q * tm.q")
    lines.append("    let dl : NBox := ⟨p2 * unit + q2 * tl2.lo, p2 * unit + q2 * tl2.hi⟩")
    lines.append("    let inv_dl := dl.recipGe1")
    lines.append("    let rl := inv_dl.scale (2 * tm.p * tm.q)")
    lines.append("    let r52_hi := ((rl.mul rl).mul rl.root).hi")
    lines.append("    let v_lo := ((tl2.scale (p2 * q2)).mul inv_dl).lo")
    lines.append("    let x0_lo := 4 * v_lo")
    lines.append("    let contrib := if tm.gPos then")
    lines.append("      if Nat.ble (3 * unit) x0_lo then 0 else")
    lines.append("        let e_hi := expNegNatHi (x0_lo / 2)")
    lines.append("        let f_hi := unit - x0_lo / 3")
    lines.append("        let ph_ub := (f_hi * e_hi + unitM1) / unit")
    lines.append("        (tm.gAbs * ((r52_hi * ph_ub + unitM1) / unit) + unitM1) / unit")
    lines.append("    else")
    lines.append("      let x1 := if Nat.ble (5 * unit) x0_lo then x0_lo else 5 * unit")
    lines.append("      let e_hi := expNegNatHi (x1 / 2)")
    lines.append("      let f_hi := (x1 + 2) / 3 - unit")
    lines.append("      let ph_neg := (f_hi * e_hi + unitM1) / unit")
    lines.append("      (tm.gAbs * ((r52_hi * ph_neg + unitM1) / unit) + unitM1) / unit")
    lines.append("    acc + contrib) 0")
    lines.append("  let kSlab := (2 * th3_hi * raw + unitM1) / unit")
    lines.append("  let lhsPen := (certAlpha * (unit + tl)) / unit")
    lines.append("  Nat.ble (kSlab + 1) lhsPen && Nat.ble unit (2 * (lhsPen - kSlab))")
    lines.append("")
    lines.append("/-- Inductive dyadic subdivision tree with untrusted leaf error hint. -/")
    lines.append("inductive Tree where")
    lines.append("  | leaf (errHint : Nat)")
    lines.append("  | splitT (l r : Tree)")
    lines.append("  | splitU (l r : Tree)")
    lines.append("deriving Repr, DecidableEq")
    lines.append("")
    lines.append("def Tree.leaves : Tree → Nat")
    lines.append("  | .leaf _ => 1")
    lines.append("  | .splitT l r => l.leaves + r.leaves")
    lines.append("  | .splitU l r => l.leaves + r.leaves")
    lines.append("")
    lines.append("def checkTree (tl th ul uh : Nat) : Tree → Bool")
    lines.append("  | .leaf errHint => checkBox tl th ul uh errHint")
    lines.append("  | .splitT l r =>")
    lines.append("    let mid := (tl + th) / 2")
    lines.append("    Nat.beq (tl + th) (2 * mid) && checkTree tl mid ul uh l && checkTree mid th ul uh r")
    lines.append("  | .splitU l r =>")
    lines.append("    let mid := (ul + uh) / 2")
    lines.append("    Nat.beq (ul + uh) (2 * mid) && checkTree tl th ul mid l && checkTree tl th mid uh r")
    lines.append("")
    lines.append("def checkSegTrees (tl th : Nat) : List (Nat × Nat × Tree) → Bool")
    lines.append("  | [] => true")
    lines.append("  | (ul, uh, tr) :: rest => checkTree tl th ul uh tr && checkSegTrees tl th rest")
    lines.append("")
    lines.append("def uCoverEnd : Nat := 2 * unit")
    lines.append("def uSegmentsOK (lo : Nat) : List (Nat × Nat × Tree) → Bool")
    lines.append("  | [] => Nat.beq lo uCoverEnd")
    lines.append("  | (ul, uh, _) :: rest => Nat.beq lo ul && Nat.ble ul uh && uSegmentsOK uh rest")
    lines.append("")
    lines.append("theorem small_theta_tail_ok : smallThetaTailOK = true := by decide +kernel")
    lines.append("")

    for s_idx, ((tl, th), seg_trees) in enumerate(zip(slabs, slab_trees)):
        lines.append(f"def slab{s_idx}Tl : Nat := {tl}")
        lines.append(f"def slab{s_idx}Th : Nat := {th}")
        lines.append(f"def slab{s_idx}Trees : List (Nat × Nat × Tree) := [")
        st_strs = [f"  ({ul}, {uh}, {fmt_tree(tr)})" for ul, uh, tr in seg_trees]
        lines.append(",\n".join(st_strs) + "\n]")
        lines.append(f"theorem slab{s_idx}_tail_ok : largeUTailSlabOK slab{s_idx}Tl slab{s_idx}Th = true := by decide +kernel")
        lines.append(f"theorem slab{s_idx}_cover_ok : uSegmentsOK 0 slab{s_idx}Trees = true := by decide +kernel")
        lines.append(f"theorem slab{s_idx}_boxes_ok : checkSegTrees slab{s_idx}Tl slab{s_idx}Th slab{s_idx}Trees = true := by decide +kernel")
        lines.append("")

    all_leaves_expr = " + ".join(f"(slab{s}Trees.foldl (fun n p => n + p.2.2.leaves) 0)" for s in range(len(slabs)))
    lines.append(f"theorem total_leaves_eq : {all_leaves_expr} = {total_leaves} := by decide +kernel")
    lines.append(f"-- Total certified leaves: {total_leaves}, certified C <= {float(C_rat):.8f}")
    lines.append("end PerdewSunSchurPSD.M1Interval")
    Path(out_path).write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {out_path} ({len(lines)} lines, {total_leaves} leaves)")


def main():
    widths, C_num, G_num14, alpha_num, knots_num, h_num, hinge_d, C_rat = solve_certificate(
        widths=(3, 7, 13), margin=0.0065, tr_penalty=0.0007
    )
    knots_i = [kn * (UNIT // 64) for kn in knots_num]
    h_i = [hn * (UNIT // 4096) for hn in h_num]
    alpha_i = alpha_num * (UNIT // 4096)
    G_i = [[int(G_num14[i, j]) * (UNIT // 16384) for j in range(3)] for i in range(3)]

    slabs = [
        (UNIT // 32, UNIT // 16),
        (UNIT // 16, UNIT // 8),
        (UNIT // 8, UNIT // 4),
        (UNIT // 4, 3 * (UNIT // 8)),
        (3 * (UNIT // 8), UNIT // 2),
        (UNIT // 2, 5 * (UNIT // 8)),
        (5 * (UNIT // 8), 3 * (UNIT // 4)),
        (3 * (UNIT // 4), 7 * (UNIT // 8)),
        (7 * (UNIT // 8), UNIT),
    ]

    u_segs = list(zip(knots_i[:-1], knots_i[1:])) + [(knots_i[-1], 2 * UNIT)]
    slab_trees = []
    total_leaves = 0
    max_depth = 0
    per_slab = []
    for s_idx, (tl, th) in enumerate(slabs):
        seg_trees = []
        sc = 0
        for ul, uh in u_segs:
            tr, n_leaves, d = build_tree(widths, G_i, alpha_i, knots_i, h_i, tl, th, ul, uh)
            seg_trees.append((ul, uh, tr))
            sc += n_leaves
            total_leaves += n_leaves
            max_depth = max(max_depth, d)
        slab_trees.append(seg_trees)
        per_slab.append(sc)
    print(f"Built ULTRA-FAST PURE-NAT dyadic cover: total_leaves={total_leaves}, max_depth={max_depth}, per_slab={per_slab}")
    out_path = Path(__file__).resolve().parent.parent / "lean" / "PerdewSunSchurPSD" / "M1CertData.lean"
    emit_lean(widths, C_num, G_num14, alpha_num, knots_num, h_num, slabs, slab_trees, total_leaves, C_rat, out_path)


if __name__ == "__main__":
    main()
