"""Exact-rational 5-radius geometry certifier for Li2- (Z=3, N=5):
Tier 1: outer (OUTER_C = 15/13 on outer 3 + triangle)
Tier 2: triangle (all 10 pairs)
Tier 2.5: p1_gram (zero-Barta Young + P1 PSD Gram on subsets, exact cube_bracket)
Tier 3: p12 (P1+P2 PSD + constant-K Barta + exact AM-GM/convexity + integer Bernstein)
"""
import argparse
from bisect import bisect_right
from fractions import Fraction as Q
from itertools import combinations
import json
import math
from math import comb, isqrt
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).parent))
import li5_p2_radial as rad

Z = rad.Z
N = rad.N
BETA = rad.BETA
THETA = rad.THETA
B_MOM = rad.B
D_MOM = rad.D
RATE = rad.RATE
KN = rad.KN
FIELD = rad.FIELD
TARGET = rad.GEOMETRY_TARGET
MAX_R = rad.MAX_R
OUTER_C = rad.OUTER_C
PAIRS = tuple(combinations(range(N), 2))
GRAM_PREC = 10**6


# ==================== EXACT RATIONAL PRIMITIVES (ZERO FLOAT IN REPLAY) ====================

def screen_q(r):
    k = bisect_right(KN, r) - 1
    if k >= len(KN) - 1:
        return FIELD[-1]
    return FIELD[k] + (FIELD[k + 1] - FIELD[k]) * (r - KN[k]) / (KN[k + 1] - KN[k])


def min_1d_q(i, lo, hi, line_coef, quad_coef=Q(0)):
    """Exact rational min over r in [lo, hi] of line_coef*r + quad_coef*r^2 - screen(r) + moment_i(r),
    for any quad_coef <= 0.
    """
    assert quad_coef <= 0
    pts = [lo]
    for k in KN:
        if lo < k < hi:
            pts.append(k)
    if i < len(B_MOM) and lo < B_MOM[i] < hi:
        pts.append(B_MOM[i])
    pts.append(hi)
    pts = sorted(set(pts))

    best = None
    def upd(val):
        nonlocal best
        if best is None or val < best:
            best = val

    if i >= len(B_MOM):
        # Concave on each knot segment => min at knot/endpoint
        for r in pts:
            upd(line_coef * r + quad_coef * r * r - screen_q(r))
        return best

    bm, dm, lam = B_MOM[i], D_MOM[i], RATE[i]
    jump = lam / (2 * dm)
    for r in pts:
        base = line_coef * r + quad_coef * r * r - screen_q(r)
        if r < bm:
            upd(base)
        else:
            upd(base + lam * (r - bm) ** 2 - jump)
    a2 = lam + quad_coef
    if a2 > 0:
        for p, q in zip(pts, pts[1:]):
            if p >= bm and q > p:
                sg = (screen_q(q) - screen_q(p)) / (q - p)
                r_star = (2 * lam * bm - (line_coef - sg)) / (2 * a2)
                if p < r_star < q:
                    upd(line_coef * r_star + quad_coef * r_star * r_star - screen_q(r_star)
                        + lam * (r_star - bm) ** 2 - jump)
    return best


def tangent_sum_q(a, b, beta):
    s = a + b
    num = a * a + b * b + beta
    y = num / s
    denom = num / (s * s)
    return y, 2 * a / s - denom, 2 * b / s - denom


def cube_bracket_q(q, grid=GRAM_PREC):
    assert q > 0
    target = q.numerator * (grid ** 3) // q.denominator
    high = 1 << ((target.bit_length() + 2) // 3)
    low = 0
    while high - low > 1:
        mid = (high + low) // 2
        if mid ** 3 <= target:
            low = mid
        else:
            high = mid
    if high ** 3 <= target:
        low = high
    assert low ** 3 <= target < (low + 1) ** 3
    return Q(low, grid), Q(low + 1, grid)


def gram_matrix_q(factors):
    den = GRAM_PREC * GRAM_PREC
    return tuple(tuple(sum(Q(v[i] * v[j], den) for v in factors)
                       for j in range(N)) for i in range(N))


def bound_zero_barta_q(box, K=None, subset=(), outer=False):
    """Exact rational Tier-1 (outer), Tier-2 (triangle), or Tier-2.5 (p1_gram) lower bound."""
    lo, hi = zip(*box)
    mid = tuple((a + b) / 2 for a, b in box)
    const = Q(0)
    line = [Q(-Z)] * N
    quad = [Q(0)] * N
    if outer:
        for i in (2, 3, 4):
            line[i] += OUTER_C
    subset_set = set(subset)
    for i, j in PAIRS:
        a, b = mid[i], mid[j]
        if i in subset_set and j in subset_set:
            coef = cube_bracket_q(K[i][j])[0]
            p, q = cube_bracket_q(BETA + a * a + b * b)
            scale = 2 * coef / q
            dx, dy = scale * a, scale * b
            const += Q(3, 2) * coef * p * p - dx * a - dy * b
            const -= 2 * coef * (1 / p - 1 / q) * (a * (a - lo[i]) + b * (b - lo[j]))
        else:
            total = hi[i] + hi[j]
            if total == 0:
                continue
            if outer and i >= 2:
                y = 2 * BETA / total - BETA * (a + b) / (total * total)
                dx = dy = -BETA / (total * total)
            else:
                y, dx, dy = tangent_sum_q(a, b, Q(0))
                y += 2 * BETA / total - BETA * (a + b) / (total * total)
                dx -= BETA / (total * total)
                dy -= BETA / (total * total)
            const += y - dx * a - dy * b
        line[i] += dx
        line[j] += dy
    for i in subset_set:
        quad[i] = -sum(K[i][j] for j in subset_set) / 2
    return const + sum(min_1d_q(i, lo[i], hi[i], line[i], quad[i]) for i in range(N))


def poly_add(*terms):
    L = max(len(p) for p in terms)
    out = [Q(0)] * L
    for p in terms:
        for idx, c in enumerate(p):
            out[idx] += c
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_mul(p, q):
    out = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    out[i + j] += a * b
    return out


def poly_scale(p, k):
    return [c * k for c in p]


def bernstein_nonneg(poly, lo, hi, max_depth=8):
    """Exact integer-scaled Bernstein positivity check for poly(d) >= 0 on [lo, hi]."""
    deg = len(poly) - 1
    width = hi - lo
    if width == 0:
        val = Q(0)
        for c in reversed(poly):
            val = val * lo + c
        return val >= 0
    powers = [width ** k * sum(poly[j] * comb(j, k) * lo ** (j - k) for j in range(k, deg + 1))
              for k in range(deg + 1)]
    coeffs = [sum(powers[j] * Q(comb(i, j), comb(deg, j)) for j in range(i + 1))
              for i in range(deg + 1)]
    denom = math.lcm(*(c.denominator for c in coeffs))
    irow = [int(c * denom) for c in coeffs]

    def rec(row, depth):
        if min(row) >= 0:
            return True
        if row[0] < 0 or row[-1] < 0 or depth == 0:
            return False
        d = len(row) - 1
        cur = row
        left = [cur[0] << d]
        right = [cur[-1] << d]
        for s in range(1, d + 1):
            cur = [cur[k] + cur[k + 1] for k in range(len(cur) - 1)]
            shift = d - s
            left.append(cur[0] << shift)
            right.append(cur[-1] << shift)
        return rec(left, depth - 1) and rec(right[::-1], depth - 1)

    return rec(irow, max_depth)


def sqrt_lo_q(q, denom=10**6):
    assert q > 0
    k = isqrt(q.numerator * denom * denom // q.denominator)
    r = Q(k, denom)
    assert r * r <= q
    return r


def sqrt_hi_q(q, denom=10**6):
    assert q >= 0
    if q == 0:
        return Q(0)
    k = isqrt(q.numerator * denom * denom // q.denominator)
    if k * k * q.denominator < q.numerator * denom * denom:
        k += 1
    r = Q(k, denom)
    assert r * r >= q
    return r


def quad_min_on_interval(a, b, c, lo, hi):
    vals = [a * lo * lo + b * lo + c, a * hi * hi + b * hi + c]
    if a > 0:
        t0 = -b / (2 * a)
        if lo < t0 < hi:
            vals.append(a * t0 * t0 + b * t0 + c)
    return min(vals)


def verify_p12_barta_q(box, cert):
    """100% exact rational verifier for Tier-3 (P1+P2 PSD + constant-K Barta + Bernstein)."""
    lo, hi = zip(*box)
    mid = tuple((a + b) / 2 for a, b in box)
    rad_half = tuple((b - a) / 2 for a, b in box)

    K_vec = cert["K"]
    s_vec = cert["s"]
    t_star = cert["t_star"]
    U_rows = cert["U"]
    V_rows = cert["V"]
    d_slopes = cert["d_slopes"]
    m_vals = cert["m_vals"]
    t_cuts = cert["t_cuts"]

    K = [[Q(0)] * N for _ in range(N)]
    Tst = [[Q(0)] * N for _ in range(N)]
    for idx, (i, j) in enumerate(PAIRS):
        K[i][j] = K[j][i] = K_vec[idx]
        Tst[i][j] = Tst[j][i] = t_star[idx]

    A_mat = [[sum(row[i] * row[j] for row in U_rows) for j in range(N)] for i in range(N)]
    B_mat = [[sum(row[i] * row[j] for row in V_rows) for j in range(N)] for i in range(N)]

    const = -sum(A_mat[i][i] + B_mat[i][i] for i in range(N))
    line = [Q(-Z)] * N

    c_lo = [Q(0)] * N
    c_hi = [Q(0)] * N
    for m in range(N):
        active = (s_vec[m] != 0) or any(K[m][j] != 0 for j in range(N))
        if not active:
            continue
        assert lo[m] > 0
        c_lo[m] = THETA * (1 + BETA / (hi[m] * hi[m])) / 2
        c_hi[m] = THETA * (1 + BETA / (lo[m] * lo[m])) / 2
        c_mid = THETA * (1 + BETA / (mid[m] * mid[m])) / 2

        em = -(sum(K[m][j] ** 2 for j in range(N)) + s_vec[m] ** 2
               + 2 * (1 - s_vec[m]) * sum(K[m][j] * Tst[m][j] for j in range(N) if j != m)
               + 2 * sum(K[m][i] * K[m][j] * Tst[i][j] for i, j in PAIRS if i != m and j != m))
        if em >= 0:
            slope = -em * THETA * BETA / (mid[m] ** 3)
            const += em * c_mid - slope * mid[m]
            line[m] += slope
        else:
            if hi[m] > lo[m]:
                slope = em * (c_lo[m] - c_hi[m]) / (hi[m] - lo[m])
                const += em * c_hi[m] - slope * lo[m]
                line[m] += slope
            else:
                const += em * c_lo[m]

    for idx, (i, j) in enumerate(PAIRS):
        g_lo, g_hi = Q(0), Q(0)
        for m in range(N):
            if m == i:
                pi = -2 * (1 - s_vec[i]) * K[i][j]
            elif m == j:
                pi = -2 * (1 - s_vec[j]) * K[i][j]
            else:
                pi = -2 * K[m][i] * K[m][j]
            if pi != 0:
                p1, p2 = pi * c_lo[m], pi * c_hi[m]
                g_lo += min(p1, p2)
                g_hi += max(p1, p2)

        Aij, Bij = A_mat[i][j], B_mat[i][j]
        ri, rj = mid[i], mid[j]
        wi, wj = rad_half[i], rad_half[j]

        if g_lo == 0 and g_hi == 0 and Aij == 0 and Bij == 0 and t_cuts[idx] is None:
            total = hi[i] + hi[j]
            y, dx, dy = tangent_sum_q(ri, rj, Q(0))
            y += 2 * BETA / total - BETA * (ri + rj) / (total * total)
            dx -= BETA / (total * total)
            dy -= BETA / (total * total)
            const += y - dx * ri - dy * rj
            line[i] += dx
            line[j] += dy
            continue

        di, dj = d_slopes[idx]
        m_ij = m_vals[idx]
        t_cut = t_cuts[idx]
        ts = t_star[idx]
        A0 = ri * ri + rj * rj + BETA

        d_sq_min = ri * ri + rj * rj - 2 * ri * rj * t_cut
        assert d_sq_min > 0
        d_min = sqrt_lo_q(d_sq_min)
        d_max = ri + rj
        assert d_min > 0 and d_min <= d_max

        inv2rr = Q(1) / (2 * ri * rj)
        t_poly = [(ri * ri + rj * rj) * inv2rr, Q(0), -inv2rr]
        t2_poly = poly_add(poly_scale(poly_mul(t_poly, t_poly), Q(3)), [Q(-1)])

        gammas = [g_lo] if g_lo == g_hi else [g_lo, g_hi]
        corners = [(u, v) for u in ({-wi, wi}) for v in ({-wj, wj})]

        for gam in gammas:
            ang_t = poly_add(
                poly_scale(t_poly, gam - 2 * Aij),
                poly_scale(t2_poly, -Bij),
                [-gam * ts - m_ij],
            )
            for u, v in corners:
                uv_rr = u * v / (ri * rj)
                c0_f = (-A0 / ri * (ri * ri - rj * rj) * u
                        - A0 / rj * (rj * rj - ri * ri) * v
                        - A0 * (u * u + v * v - uv_rr * (ri * ri + rj * rj)))
                c2_f = 2 * A0 + (4 * ri - A0 / ri) * u + (4 * rj - A0 / rj) * v - A0 * uv_rr
                lin_shift = -di * (ri + u) - dj * (rj + v)
                poly_deg4 = poly_add(ang_t, [lin_shift])
                poly_full = poly_add([c0_f, Q(0), c2_f], [Q(0), Q(0), Q(0)] + poly_scale(poly_deg4, Q(2)))
                assert bernstein_nonneg(poly_full, d_min, d_max, max_depth=8), f"Bernstein fail {(i,j)}"

        if t_cut < 1:
            gap_max = max(abs(hi[i] - lo[j]), abs(hi[j] - lo[i]))
            D_max_sq = gap_max * gap_max + 2 * hi[i] * hi[j] * (1 - t_cut)
            D_max = sqrt_hi_q(D_max_sq)
            f_min_close = (lo[i] * lo[i] + lo[j] * lo[j] + BETA) / D_max
            lin_pen = max(di * lo[i], di * hi[i]) + max(dj * lo[j], dj * hi[j])
            for gam in gammas:
                qmin = quad_min_on_interval(-3 * Bij, gam - 2 * Aij, Bij - gam * ts, t_cut, Q(1))
                assert f_min_close + qmin - lin_pen >= m_ij, f"Close fail {(i,j)}"

        const += m_ij
        line[i] += di
        line[j] += dj

    return const + sum(min_1d_q(i, lo[i], hi[i], line[i]) for i in range(N))


def normalize_box(box):
    lo, hi = map(list, zip(*box))
    for i in range(1, N):
        lo[i] = max(lo[i], lo[i - 1])
    for i in range(N - 2, -1, -1):
        hi[i] = min(hi[i], hi[i + 1])
    return tuple(zip(lo, hi))


def split_box(box, axis, cut=None):
    low, high = box[axis]
    mid = (low + high) / 2 if cut is None else cut
    assert low < mid < high
    return [normalize_box(box[:axis] + (sub,) + box[axis + 1:]) for sub in ((low, mid), (mid, high))]


# ==================== FAST NUMERICAL PROPOSALS (USED ONLY IN SEARCH) ====================

def propose_p1_gram(box, subset, np_mod, min_fn):
    """Rank-1 Young+P1 Gram proposal on subset (same ultra-fast method as he4_geometry.py!)."""
    np = np_mod
    center = np.array([float((a + b) / 2) for a, b in box])[list(subset)]
    ij = np.triu_indices(len(subset), 1)
    a, b = center[ij[0]], center[ij[1]]
    w = (float(BETA) + a * a + b * b) ** (2.0 / 3.0)
    kinetic = center ** 2

    def fun(x):
        v = np.exp(x)
        third = v ** 3
        cross = w * v[ij[0]] * v[ij[1]]
        s_th = float(np.sum(third))
        k_th = float(kinetic @ third)
        remainder = -0.5 * k_th * s_th
        grad = -1.5 * third * (kinetic * s_th + k_th)
        np.add.at(grad, ij[0], 1.5 * cross)
        np.add.at(grad, ij[1], 1.5 * cross)
        return -(1.5 * float(np.sum(cross)) + remainder), -grad

    shell = max(0.05, float(np.median(center)))
    scale = ((float(BETA) + 2.0 * shell ** 2) / (math.sqrt(8.0 / 3.0) * shell) ** 3) ** (1.0 / 6.0)
    initial = np.full(len(subset), math.log(max(1e-3, scale)))
    opt = min_fn(fun, initial, jac=True, method="L-BFGS-B",
                 bounds=[(-10.0, 8.0)] * len(subset),
                 options={"maxiter": 25, "ftol": 1e-8, "gtol": 1e-6})
    vec = [0] * N
    for i, val in zip(subset, np.exp(3.0 * opt.x)):
        vec[i] = max(1, round(float(val) * GRAM_PREC))
    return [vec]


def _float_min_1d(i, lo, hi, line_coef, KN_f, FIELD_f, B_f, D_f, RATE_f):
    pts = [lo]
    for k in KN_f:
        if lo < k < hi:
            pts.append(k)
    if i < len(B_f) and lo < B_f[i] < hi:
        pts.append(B_f[i])
    pts.append(hi)
    pts = sorted(set(pts))

    def scr(r):
        k = bisect_right(KN_f, r) - 1
        if k >= len(KN_f) - 1:
            return FIELD_f[-1]
        return FIELD_f[k] + (FIELD_f[k + 1] - FIELD_f[k]) * (r - KN_f[k]) / (KN_f[k + 1] - KN_f[k])

    if i >= len(B_f):
        return min(line_coef * r - scr(r) for r in pts)
    bm, dm, lam = B_f[i], D_f[i], RATE_f[i]
    jump = lam / (2.0 * dm)
    best = 1e30
    for r in pts:
        v = line_coef * r - scr(r)
        if r >= bm:
            v += lam * (r - bm) ** 2 - jump
        if v < best:
            best = v
    for p, q in zip(pts, pts[1:]):
        if p >= bm and q > p:
            sg = (scr(q) - scr(p)) / (q - p)
            rs = bm - (line_coef - sg) / (2.0 * lam)
            if p < rs < q:
                v = line_coef * rs - scr(rs) + lam * (rs - bm) ** 2 - jump
                if v < best:
                    best = v
    return best


def eval_and_build_cert(box, K_q, s_q, U_q, V_q, np_mod):
    np = np_mod
    lo_f = np.array([float(a) for a, _ in box])
    hi_f = np.array([float(b) for _, b in box])
    mid_f = 0.5 * (lo_f + hi_f)
    w_f = 0.5 * (hi_f - lo_f)
    beta_f, theta_f = float(BETA), float(THETA)
    KN_f = [float(x) for x in KN]
    FIELD_f = [float(x) for x in FIELD]
    B_f = [float(x) for x in B_MOM]
    D_f = [float(x) for x in D_MOM]
    RATE_f = [float(x) for x in RATE]

    K_f = np.zeros((N, N))
    for idx, (i, j) in enumerate(PAIRS):
        K_f[i, j] = K_f[j, i] = float(K_q[idx])
    s_f = np.array([float(v) for v in s_q])
    A_f = sum(np.outer([float(v) for v in r], [float(v) for v in r]) for r in U_q) if U_q else np.zeros((N, N))
    B_f_mat = sum(np.outer([float(v) for v in r], [float(v) for v in r]) for r in V_q) if V_q else np.zeros((N, N))

    c_lo_f = np.zeros(N); c_hi_f = np.zeros(N); c_mid_f = np.zeros(N)
    for m in range(N):
        if s_f[m] != 0 or np.any(K_f[m] != 0):
            if box[m][0] == 0:
                return -1e9, None, np.ones(N)
            c_lo_f[m] = 0.5 * theta_f * (1.0 + beta_f / (hi_f[m] ** 2))
            c_hi_f[m] = 0.5 * theta_f * (1.0 + beta_f / (lo_f[m] ** 2))
            c_mid_f[m] = 0.5 * theta_f * (1.0 + beta_f / (mid_f[m] ** 2))

    ts_grid = np.linspace(-1.0, 1.0, 121)
    t_star_q = []
    d_slopes_q = []
    t_cuts_q = []
    m_vals_q = []
    t_star_f = np.zeros(10)

    g_lo_arr = np.zeros(10); g_hi_arr = np.zeros(10); g_mid_arr = np.zeros(10)
    for idx, (i, j) in enumerate(PAIRS):
        g_mid = -2.0 * (c_mid_f[i] * (1 - s_f[i]) + c_mid_f[j] * (1 - s_f[j])) * K_f[i, j]
        g_lo_v, g_hi_v = 0.0, 0.0
        for m in range(N):
            if m != i and m != j:
                g_mid -= 2.0 * c_mid_f[m] * K_f[m, i] * K_f[m, j]
            pi = (-2.0 * (1 - s_f[i]) * K_f[i, j] if m == i else
                  -2.0 * (1 - s_f[j]) * K_f[i, j] if m == j else
                  -2.0 * K_f[m, i] * K_f[m, j])
            if pi != 0:
                g_lo_v += min(pi * c_lo_f[m], pi * c_hi_f[m])
                g_hi_v += max(pi * c_lo_f[m], pi * c_hi_f[m])
        g_lo_arr[idx], g_hi_arr[idx], g_mid_arr[idx] = g_lo_v, g_hi_v, g_mid

    for idx, (i, j) in enumerate(PAIRS):
        ri, rj = mid_f[i], mid_f[j]
        A0 = ri * ri + rj * rj + beta_f
        ds = np.sqrt(np.maximum(1e-24, ri * ri + rj * rj - 2.0 * ri * rj * ts_grid))
        phi = A0 / ds + (g_mid_arr[idx] - 2.0 * A_f[i, j]) * ts_grid - B_f_mat[i, j] * (3.0 * ts_grid * ts_grid - 1.0)
        pmin = float(np.min(phi))
        mask = phi <= pmin + 0.05
        t_lo_m, t_hi_m = float(ts_grid[mask][0]), float(ts_grid[mask][-1])
        t_avg = 0.5 * (t_lo_m + t_hi_m)
        ts_q = Q(round(t_avg * 1000), 1000)
        t_star_q.append(ts_q)
        t_star_f[idx] = float(ts_q)

        def derivs(tv):
            d0 = math.sqrt(max(1e-24, ri * ri + rj * rj - 2.0 * ri * rj * tv))
            return (2.0 * ri / d0 - A0 * (ri - rj * tv) / (d0 ** 3),
                    2.0 * rj / d0 - A0 * (rj - ri * tv) / (d0 ** 3))
        gi1, gj1 = derivs(t_lo_m)
        gi2, gj2 = derivs(t_hi_m)
        d_slopes_q.append((Q(round(0.5 * (gi1 + gi2) * 4000), 4000),
                           Q(round(0.5 * (gj1 + gj2) * 4000), 4000)))

    const_f = -float(np.trace(A_f) + np.trace(B_f_mat))
    line_f = np.full(N, -float(Z))
    Tst_f = np.zeros((N, N))
    for idx, (i, j) in enumerate(PAIRS):
        Tst_f[i, j] = Tst_f[j, i] = t_star_f[idx]

    for m in range(N):
        if s_f[m] == 0 and not np.any(K_f[m] != 0):
            continue
        em = -(float(np.sum(K_f[m] ** 2)) + s_f[m] ** 2
               + 2.0 * (1.0 - s_f[m]) * float(np.sum(K_f[m] * Tst_f[m]))
               + 2.0 * sum(K_f[m, i] * K_f[m, j] * Tst_f[i, j] for i, j in PAIRS if i != m and j != m))
        if em >= 0:
            slope = -em * theta_f * beta_f / (mid_f[m] ** 3)
            const_f += em * c_mid_f[m] - slope * mid_f[m]
            line_f[m] += slope
        else:
            if hi_f[m] > lo_f[m]:
                slope = em * (c_lo_f[m] - c_hi_f[m]) / (hi_f[m] - lo_f[m])
                const_f += em * c_hi_f[m] - slope * lo_f[m]
                line_f[m] += slope
            else:
                const_f += em * c_lo_f[m]

    axis_loss = np.zeros(N)
    for idx, (i, j) in enumerate(PAIRS):
        ri, rj = mid_f[i], mid_f[j]
        wi, wj = w_f[i], w_f[j]
        Aij, Bij = A_f[i, j], B_f_mat[i, j]
        g_lo_v, g_hi_v = g_lo_arr[idx], g_hi_arr[idx]

        if g_lo_v == 0 and g_hi_v == 0 and Aij == 0 and Bij == 0:
            s = ri + rj
            total = hi_f[i] + hi_f[j]
            num = ri * ri + rj * rj
            y = num / s + 2.0 * beta_f / total - beta_f * s / (total * total)
            den = num / (s * s)
            dx = 2.0 * ri / s - den - beta_f / (total * total)
            dy = 2.0 * rj / s - den - beta_f / (total * total)
            const_f += y - dx * ri - dy * rj
            line_f[i] += dx
            line_f[j] += dy
            t_cuts_q.append(None)
            m_vals_q.append(None)
            continue

        A0 = ri * ri + rj * rj + beta_f
        di_f, dj_f = float(d_slopes_q[idx][0]), float(d_slopes_q[idx][1])
        ts_f = t_star_f[idx]
        gap_max = max(abs(hi_f[i] - lo_f[j]), abs(hi_f[j] - lo_f[i]))
        lin_pen = max(di_f * lo_f[i], di_f * hi_f[i]) + max(dj_f * lo_f[j], dj_f * hi_f[j])
        corners_f = [(-wi, -wj), (-wi, wj), (wi, -wj), (wi, wj)]

        cands = [Q(1)] if abs(ri - rj) > 1e-5 * (ri + rj) else []
        cands.extend([Q(k, 20) for k in (19, 18, 16, 14, 11, 7, 0)])

        best_m = -1e30
        best_tc = Q(1)
        ds_m = np.sqrt(np.maximum(1e-24, ri * ri + rj * rj - 2.0 * ri * rj * ts_grid))
        phi_mid = A0 / ds_m + (g_mid_arr[idx] - 2.0 * Aij) * ts_grid - Bij * (3.0 * ts_grid * ts_grid - 1.0) - g_mid_arr[idx] * ts_f - di_f * ri - dj_f * rj
        pt_m = float(np.min(phi_mid))

        for tc in cands:
            tcf = float(tc)
            d_sq_min = ri * ri + rj * rj - 2.0 * ri * rj * tcf
            if d_sq_min <= 1e-12:
                continue
            d_lo = math.sqrt(d_sq_min)
            d_hi = ri + rj
            d_pts = np.linspace(d_lo, d_hi, 65)
            t_pts = (ri * ri + rj * rj - d_pts * d_pts) / (2.0 * ri * rj)
            t2_pts = 3.0 * t_pts * t_pts - 1.0
            gi_pts = 2.0 * ri / d_pts - A0 * (ri * ri - rj * rj + d_pts * d_pts) / (2.0 * ri * d_pts ** 3)
            gj_pts = 2.0 * rj / d_pts - A0 * (rj * rj - ri * ri + d_pts * d_pts) / (2.0 * rj * d_pts ** 3)
            m_reg1 = 1e30
            gam_list = (g_lo_v,) if g_lo_v == g_hi_v else (g_lo_v, g_hi_v)
            for gam in gam_list:
                base_p = A0 / d_pts + (gam - 2.0 * Aij) * t_pts - Bij * t2_pts - gam * ts_f - di_f * ri - dj_f * rj
                for u, v in corners_f:
                    rem = A0 * (u * u + v * v - 2.0 * u * v * t_pts) / (2.0 * d_pts ** 3)
                    val_p = base_p + (gi_pts - di_f) * u + (gj_pts - dj_f) * v - rem
                    mv = float(np.min(val_p))
                    if mv < m_reg1:
                        m_reg1 = mv
            m_tot = m_reg1
            if tc < 1:
                D_max = math.sqrt(gap_max * gap_max + 2.0 * hi_f[i] * hi_f[j] * (1.0 - tcf))
                f_close = (lo_f[i] ** 2 + lo_f[j] ** 2 + beta_f) / D_max
                m_reg2 = 1e30
                for gam in gam_list:
                    a2, b2, c2 = -3.0 * Bij, gam - 2.0 * Aij, Bij - gam * ts_f
                    qv = min(a2 * tcf * tcf + b2 * tcf + c2, a2 + b2 + c2)
                    if a2 > 0:
                        t0 = -b2 / (2.0 * a2)
                        if tcf < t0 < 1.0:
                            qv = min(qv, a2 * t0 * t0 + b2 * t0 + c2)
                    mv2 = f_close + qv - lin_pen
                    if mv2 < m_reg2:
                        m_reg2 = mv2
                m_tot = min(m_tot, m_reg2)
            if m_tot > best_m:
                best_m = m_tot
                best_tc = tc

        pair_loss = max(0.0, pt_m - best_m)
        axis_loss[i] += pair_loss * (wi / (wi + wj + 1e-12))
        axis_loss[j] += pair_loss * (wj / (wi + wj + 1e-12))
        t_cuts_q.append(best_tc)
        m_q = Q(math.floor((best_m - 2e-4) * 4000), 4000)
        m_vals_q.append(m_q)
        const_f += float(m_q)
        line_f[i] += di_f
        line_f[j] += dj_f

    tot_f = const_f + sum(_float_min_1d(i, lo_f[i], hi_f[i], line_f[i], KN_f, FIELD_f, B_f, D_f, RATE_f) for i in range(N))
    cert = dict(K=K_q, s=s_q, t_star=t_star_q, U=U_q, V=V_q,
                d_slopes=d_slopes_q, m_vals=m_vals_q, t_cuts=t_cuts_q)
    return tot_f, cert, axis_loss


def propose_dual_at_box(box, sp_mod, np_mod):
    np = np_mod
    mid_f = np.array([float((a + b) / 2) for a, b in box])
    beta_f, theta_f = float(BETA), float(THETA)
    _, _, x = sp_mod.p12_angular_bound_and_grad(mid_f, beta_f, theta_f, rank=5, exact=False)
    nr = 5 * N
    U_raw = x[:nr].reshape(5, N)
    V_raw = x[nr:2 * nr].reshape(5, N)
    c_mid = 0.5 * theta_f * (1.0 + beta_f / (mid_f * mid_f))
    s_raw = x[2 * nr:2 * nr + N] / np.sqrt(c_mid)
    k_raw = x[2 * nr + N:2 * nr + N + 10] / np.sqrt(c_mid[sp_mod.II] + c_mid[sp_mod.JJ])

    for m in range(N):
        if box[m][0] == 0:
            s_raw[m] = 0.0
            for idx, (i, j) in enumerate(PAIRS):
                if i == m or j == m:
                    k_raw[idx] = 0.0

    def compress(M_raw, tol=5e-4):
        vals, vecs = np.linalg.eigh(M_raw.T @ M_raw)
        return [np.sqrt(val) * vec for val, vec in zip(vals, vecs.T) if val > tol]

    def rq(val, den=2000):
        return Q(round(float(val) * den), den)

    return ([rq(k) for k in k_raw], [rq(s) for s in s_raw],
            [tuple(rq(v) for v in row) for row in compress(U_raw)],
            [tuple(rq(v) for v in row) for row in compress(V_raw)])


def encode_cert(cert):
    return dict(
        K=[str(x) for x in cert["K"]],
        s=[str(x) for x in cert["s"]],
        t_star=[str(x) for x in cert["t_star"]],
        U=[[str(x) for x in row] for row in cert["U"]],
        V=[[str(x) for x in row] for row in cert["V"]],
        d_slopes=[[str(a), str(b)] for a, b in cert["d_slopes"]],
        m_vals=[None if x is None else str(x) for x in cert["m_vals"]],
        t_cuts=[None if x is None else str(x) for x in cert["t_cuts"]],
    )


def decode_cert(raw):
    return dict(
        K=[Q(x) for x in raw["K"]],
        s=[Q(x) for x in raw["s"]],
        t_star=[Q(x) for x in raw["t_star"]],
        U=[tuple(Q(x) for x in row) for row in raw["U"]],
        V=[tuple(Q(x) for x in row) for row in raw["V"]],
        d_slopes=[(Q(a), Q(b)) for a, b in raw["d_slopes"]],
        m_vals=[None if x is None else Q(x) for x in raw["m_vals"]],
        t_cuts=[None if x is None else Q(x) for x in raw["t_cuts"]],
    )


def search(output, max_nodes):
    import numpy as np
    from scipy.optimize import minimize
    import scan_li5_p2 as sp_mod

    t0 = time.monotonic()
    assert rad.tail_bound(MAX_R) >= TARGET
    root = ((Q(0), MAX_R),) * N
    active = [(root, (), None, None)]  # (box, path, parent_gram, parent_p12)
    accepted = []
    splits = {}
    lowest = None
    processed = 0
    fail = None
    tier_counts = {"outer": 0, "triangle": 0, "p1_gram": 0, "p12": 0}
    target_f = float(TARGET)

    while active and processed < max_nodes:
        box, path, parent_g, parent_p12 = active.pop()
        processed += 1

        # Tier 1: outer
        low = bound_zero_barta_q(box, outer=True)
        if low >= TARGET:
            accepted.append(["".join(path), "outer", None])
            tier_counts["outer"] += 1
            lowest = low if lowest is None else min(lowest, low)
            continue

        # Tier 2: triangle
        low2 = bound_zero_barta_q(box, outer=False)
        if low2 >= TARGET:
            accepted.append(["".join(path), "triangle", None])
            tier_counts["triangle"] += 1
            lowest = low2 if lowest is None else min(lowest, low2)
            continue

        # Tier 2.5: ZERO-BARTA Young + P1 PSD Gram (works even at lo=0 and huge boxes!!)
        rel_w_big = max(float(b - a) / (1.0 + float(a)) for a, b in box)
        new_parent_g = parent_g
        certified_g = False
        if parent_g is not None:
            pg_sub, pg_fac = parent_g
            bg = bound_zero_barta_q(box, gram_matrix_q(pg_fac), pg_sub)
            if bg >= TARGET:
                accepted.append(["".join(path), "p1_gram", [list(pg_sub), pg_fac]])
                tier_counts["p1_gram"] += 1
                lowest = bg if lowest is None else min(lowest, bg)
                certified_g = True
        if not certified_g and rel_w_big < 1.1:
            mid = [(a + b) / 2 for a, b in box]
            opts = [
                tuple(i for i, r in enumerate(mid) if 3 * r >= mid[-1]),
                tuple(range(N)),
                (1, 2, 3, 4),
                (2, 3, 4),
            ]
            subsets = list(dict.fromkeys(s for s in opts if len(s) >= 2))
            best_g = max(low, low2)
            for sub in subsets:
                fac = propose_p1_gram(box, sub, np, minimize)
                bg = bound_zero_barta_q(box, gram_matrix_q(fac), sub)
                if bg > best_g:
                    best_g = bg
                    new_parent_g = (sub, fac)
                if bg >= TARGET:
                    accepted.append(["".join(path), "p1_gram", [list(sub), fac]])
                    tier_counts["p1_gram"] += 1
                    lowest = bg if lowest is None else min(lowest, bg)
                    certified_g = True
                    break
        if certified_g:
            continue

        # Tier 3: P1 + P2 + constant-K Barta + Bernstein (only for the hard core!)
        rel_w = max(float(b - a) / (0.25 + float(a)) for a, b in box)
        axis_loss = None
        new_parent_p12 = parent_p12
        certified_t3 = False

        if rel_w < 0.70:
            def try_certify(f_val, cert):
                nonlocal lowest
                if f_val < target_f + 2e-4:
                    return False
                buf_f = min(0.015, max(0.0, (f_val - target_f) / 25.0))
                buf_q = Q(math.floor(buf_f * 2000), 2000)
                if buf_q > 0:
                    cert_buf = dict(cert)
                    cert_buf["m_vals"] = [None if m is None else m - buf_q for m in cert["m_vals"]]
                else:
                    cert_buf = cert
                for cand in (cert_buf, cert) if buf_q > 0 else (cert,):
                    try:
                        q_val = verify_p12_barta_q(box, cand)
                        if q_val >= TARGET:
                            accepted.append(["".join(path), "p12", encode_cert(cand)])
                            tier_counts["p12"] += 1
                            lowest = q_val if lowest is None else min(lowest, q_val)
                            return True
                    except AssertionError:
                        pass
                return False

            if parent_p12 is not None:
                K_p, s_p, U_p, V_p = parent_p12
                if all(box[m][0] > 0 or (s_p[m] == 0 and all(K_p[idx] == 0 for idx, (i, j) in enumerate(PAIRS) if i == m or j == m)) for m in range(N)):
                    f_val, cert, aloss = eval_and_build_cert(box, *parent_p12, np)
                    axis_loss = aloss
                    if try_certify(f_val, cert):
                        certified_t3 = True

            if not certified_t3 and rel_w < 0.42:
                dual = propose_dual_at_box(box, sp_mod, np)
                new_parent_p12 = dual
                f_val, cert, aloss = eval_and_build_cert(box, *dual, np)
                axis_loss = aloss
                if try_certify(f_val, cert):
                    certified_t3 = True

        if certified_t3:
            continue

        if len(path) >= 90:
            fail = {"box": [[str(a), str(b)] for a, b in box], "path": "".join(path),
                    "rel_w": rel_w, "outer": float(low), "tri": float(low2)}
            break

        # Choose split axis
        cut = None
        axis = None
        for m in (0, 1):
            if box[m][0] < B_MOM[m] < box[m][1] and float(box[m][1] - box[m][0]) < 1.5:
                axis = m
                cut = B_MOM[m]
                break
        if axis is None:
            if axis_loss is not None and float(np.max(axis_loss)) > 1e-3:
                scores = [float(axis_loss[i]) + 0.15 * float(box[i][1] - box[i][0]) / (0.25 + float(box[i][0]))
                          for i in range(N)]
                axis = max(range(N), key=lambda i: scores[i])
            else:
                axis = max(range(N), key=lambda i: float(box[i][1] - box[i][0]) / (0.4 + float(box[i][0])))

        pstr = "".join(path)
        splits[pstr] = [axis, None if cut is None else str(cut)]
        children = split_box(box, axis, cut)
        active.extend((ch, path + (str(j),), new_parent_g, new_parent_p12)
                      for j, ch in reversed(list(enumerate(children))))

        if processed % 500 == 0:
            print(f"proc={processed} leaves={len(accepted)} {tier_counts} active={len(active)} depth={len(path)} t={time.monotonic()-t0:.1f}s", flush=True)

    info = dict(
        status="certified" if not active and fail is None else "partial",
        target=str(TARGET),
        max_r=str(MAX_R),
        tail_bound=str(rad.tail_bound(MAX_R)),
        processed=processed,
        leaves=len(accepted),
        tier_counts=tier_counts,
        max_depth=max((len(x[0]) for x in accepted), default=0),
        smallest_slack=float(lowest - TARGET) if lowest is not None else None,
        unvisited=len(active),
        fail=fail,
        seconds=time.monotonic() - t0,
        splits=splits,
        records=accepted,
    )
    Path(output).write_text(json.dumps(info, separators=(",", ":")) + "\n")
    print({k: v for k, v in info.items() if k not in ("records", "splits")}, flush=True)


def replay(output):
    """100% EXACT RATIONAL REPLAY — zero numpy, zero scipy, zero floating point in verification!"""
    t0 = time.monotonic()
    info = json.loads(Path(output).read_text())
    assert info["status"] == "certified"
    assert Q(info["target"]) == TARGET and Q(info["max_r"]) == MAX_R
    assert rad.tail_bound(MAX_R) >= TARGET
    splits = info["splits"]
    records = {row[0]: row[1:] for row in info["records"]}
    assert len(records) == len(info["records"]) == info["leaves"]

    active = [(((Q(0), MAX_R),) * N, "")]
    seen = set()
    lowest = None
    while active:
        box, path = active.pop()
        if path not in records:
            axis, cut_str = splits[path]
            assert 0 <= axis < N
            cut = None if cut_str is None else Q(cut_str)
            for j, child in enumerate(split_box(box, axis, cut)):
                active.append((child, path + str(j)))
            continue
        assert path not in splits
        kind, payload = records[path]
        if kind == "outer":
            bound = bound_zero_barta_q(box, outer=True)
        elif kind == "triangle":
            bound = bound_zero_barta_q(box, outer=False)
        elif kind == "p1_gram":
            sub, fac = payload
            assert sub == sorted(set(sub)) and set(sub) <= set(range(N)) and len(sub) >= 2
            assert fac and all(len(v) == N for v in fac)
            K = gram_matrix_q(fac)
            assert all(K[i][j] > 0 for i, j in combinations(sub, 2))
            bound = bound_zero_barta_q(box, K, sub)
        elif kind == "p12":
            bound = verify_p12_barta_q(box, decode_cert(payload))
        else:
            raise ValueError(kind)
        assert bound >= TARGET, (path, kind, float(bound))
        lowest = bound if lowest is None else min(lowest, bound)
        seen.add(path)
    assert seen == set(records)
    print(json.dumps(dict(
        status="replayed_exact_rational",
        leaves=len(seen),
        max_depth=max(map(len, seen)),
        smallest_slack=float(lowest - TARGET),
        seconds=time.monotonic() - t0,
    ), indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output")
    parser.add_argument("--max-nodes", type=int, default=30000)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    replay(args.output) if args.replay else search(args.output, args.max_nodes)
